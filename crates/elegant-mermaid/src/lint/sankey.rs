use crate::diag::Diagnostic;
use crate::r#gen::lintrules::LintRule;
use crate::model::sankey::{Model, ValueKind};
use crate::source::Span;
use std::collections::BTreeSet;

use super::common::{Block, row_diagnostic};
use super::scan::{code_lines, error_start_in};
use super::suppression::skip_blanks;

pub(crate) fn run(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for link in &model.links {
        let duplicate = !seen.insert((link.source, link.target));
        let matches = row.code == "sankey/non-positive-value"
            && link.value.kind == ValueKind::Finite
            && link.value.thousandths <= 0
            || row.code == "sankey/duplicate-link" && duplicate
            || row.code == "sankey/self-loop" && link.source == link.target;
        if matches {
            out.push(super::common::row_diagnostic(
                row,
                row.summary.to_owned(),
                link.span,
                Vec::new(),
            ));
        }
    }
    out
}

const FIELDS: usize = 3;

/// Reads the sankey lines as CSV records, the way the lexer does on valid
/// input, and reports, for a record that the parser rejects, the fields
/// beyond the third, a quote inside an unquoted field, and blanks between
/// the quotes of a field and its commas.
pub(crate) fn csv_quote(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let mut records = Records {
        b,
        row,
        quoted: false,
        line: 0,
        start: 0,
        fields: 0,
        pending: Vec::new(),
        out: Vec::new(),
    };
    for (start, end) in code_lines(b) {
        if start >= b.header.end {
            records.scan(start, end);
        }
    }
    records.out
}

struct Records<'b, 'a> {
    b: &'b Block<'a>,
    row: &'b LintRule,
    quoted: bool,
    line: usize,
    start: usize,
    fields: usize,
    pending: Vec<Diagnostic>,
    out: Vec<Diagnostic>,
}

impl Records<'_, '_> {
    fn src(&self) -> &[u8] {
        self.b.source.as_bytes()
    }

    fn scan(&mut self, start: usize, end: usize) {
        if !self.quoted {
            self.line = start;
            self.start = skip_blanks(self.src(), start, end);
            self.fields = 0;
            self.pending.clear();
        }
        let mut at = start;
        loop {
            if !self.quoted {
                at = self.open_field(at, end);
            }
            if self.quoted {
                at = self.close_quote(at, end);
                if self.quoted {
                    return;
                }
                at = self.after_quote(at, end);
            }
            self.fields += 1;
            if at >= end {
                self.finish(end);
                return;
            }
            at += 1;
        }
    }

    fn open_field(&mut self, at: usize, end: usize) -> usize {
        let first = skip_blanks(self.src(), at, end);
        if first < end && self.src()[first] == b'"' {
            if first > at {
                self.flag("blanks outside the quotes of a field".to_owned(), at, first);
            }
            self.quoted = true;
            return first + 1;
        }
        let mut stop = first;
        while stop < end && self.src()[stop] != b',' {
            stop += 1;
        }
        if self.src()[first..stop].contains(&b'"') {
            let field = trim_end(self.src(), first, stop);
            let message = format!(
                "the unquoted field {} contains a quote",
                &self.b.source[first..field]
            );
            self.flag(message, first, field);
        }
        stop
    }

    fn close_quote(&mut self, mut at: usize, end: usize) -> usize {
        while at < end {
            if self.src()[at] != b'"' {
                at += 1;
                continue;
            }
            if at + 1 < end && self.src()[at + 1] == b'"' {
                at += 2;
                continue;
            }
            self.quoted = false;
            return at + 1;
        }
        end
    }

    fn after_quote(&mut self, blanks: usize, end: usize) -> usize {
        let mut at = skip_blanks(self.src(), blanks, end);
        if at > blanks && (at == end || self.src()[at] == b',') {
            self.flag(
                "blanks outside the quotes of a field".to_owned(),
                blanks,
                at,
            );
        }
        while at < end && self.src()[at] != b',' {
            at += 1;
        }
        at
    }

    fn flag(&mut self, message: String, start: usize, end: usize) {
        let span = Span { start, end };
        self.pending
            .push(row_diagnostic(self.row, message, span, Vec::new()));
    }

    fn finish(&mut self, end: usize) {
        if self.fields > FIELDS {
            let record_end = trim_end(self.src(), self.start, end);
            let message = format!(
                "the line has {} fields, but a sankey link has {FIELDS}",
                self.fields
            );
            let span = Span {
                start: self.start,
                end: record_end,
            };
            self.pending
                .insert(0, row_diagnostic(self.row, message, span, Vec::new()));
        }
        if error_start_in(self.b, self.line, end + 1).is_some() {
            self.out.append(&mut self.pending);
        }
    }
}

fn trim_end(src: &[u8], from: usize, mut end: usize) -> usize {
    while end > from && matches!(src[end - 1], b' ' | b'\t') {
        end -= 1;
    }
    end
}

#[cfg(test)]
mod tests {
    #[test]
    fn sankey_source_predicates() {
        for (code, trigger, clean) in [
            ("sankey/non-positive-value", "A,B,0\n", "A,B,1\n"),
            ("sankey/duplicate-link", "A,B,1\nA,B,2\n", "A,B,1\nB,A,2\n"),
            ("sankey/self-loop", "A,A,1\n", "A,B,1\n"),
        ] {
            let row = crate::r#gen::lintrules::LINT_RULES
                .iter()
                .find(|r| r.code == code);
            assert!(row.is_some(), "missing rule {code}");
            let Some(row) = row else {
                continue;
            };
            for (body, count) in [(trigger, 1), (clean, 0)] {
                let source = format!("sankey-beta\n{body}");
                let (ast, diagnostics) = crate::syntax::sankey::parser::parse(&source, &[]);
                assert!(diagnostics.is_empty(), "{diagnostics:?}");
                let (model, _) = crate::model::sankey::resolve(&source, &ast);
                let findings = super::run(&model, row);
                assert_eq!(findings.len(), count, "{code}: {source}");
                for finding in findings {
                    assert_eq!(finding.code, code);
                    assert_eq!(finding.message, row.summary);
                    assert_eq!(finding.help, row.help);
                    assert!(
                        finding.span.start < finding.span.end && finding.span.end <= source.len()
                    );
                }
            }
        }
    }

    #[test]
    fn csv_quote() {
        let fields = "the line has 4 fields, but a sankey link has 3";
        let blanks = "blanks outside the quotes of a field";
        for (source, want) in [
            ("sankey-beta\nCoal,Grid,1,500\n", vec![fields]),
            ("sankey-beta\n\"Solar\" ,Grid,4\nC,D,1\n", vec![blanks]),
            ("sankey-beta\nGrid, \"Homes\",12\n", vec![blanks]),
            (
                "sankey-beta\nBio\"mass,Grid,5\n",
                vec!["the unquoted field Bio\"mass contains a quote"],
            ),
            ("sankey-beta\n\"Two\nlines, more\",B,1,9\n", vec![fields]),
            (
                "sankey-beta\n\"Wind, offshore\",Grid,10\n\"A \"\"x\"\"\",B,2\nA ,B ,10\nC,D,\"1\"  ",
                Vec::new(),
            ),
        ] {
            let config = crate::LintConfig {
                select: vec!["sankey/csv-quote".to_owned()],
                ..Default::default()
            };
            let got = crate::lint(&crate::parse(source), &config);
            let messages: Vec<&str> = got.iter().map(|d| d.message.as_str()).collect();
            assert_eq!(messages, want, "{source}");
        }
    }
}
