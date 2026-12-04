use super::common::{Block, row_diagnostic};
use super::scan;
use super::sequence::{keyword_at, quoted};
use super::suppression::skip_blanks;
use crate::diag::Diagnostic;
use crate::r#gen::lintrules::LintRule;
use crate::model::state::{Model, StatementOccurrence};
use crate::source::Span;
use std::collections::BTreeSet;

pub(crate) fn undefined_class(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let defined: BTreeSet<&str> = model
        .class_definitions
        .iter()
        .map(|definition| definition.id.as_str())
        .collect();
    let mut seen = BTreeSet::new();
    let mut out: Vec<Diagnostic> = model
        .states
        .iter()
        .flat_map(|state| &state.classes)
        .filter(|class| {
            !defined.contains(class.value.as_str())
                && class.span.end > class.span.start
                && seen.insert((class.span.start, class.span.end))
        })
        .map(|class| row_diagnostic(row, row.summary.to_owned(), class.span, Vec::new()))
        .collect();
    out.sort_by_key(|diagnostic| diagnostic.span.start);
    out
}

fn arrow_at(src: &[u8], line: (usize, usize), from: usize, limit: usize) -> Option<usize> {
    (from + 1..limit.saturating_sub(1)).find(|&i| {
        src[i] == b'-'
            && src[i + 1] == b'>'
            && src[i - 1] != b'-'
            && (i + 2 == line.1 || src[i + 2] != b'>')
            && !quoted(src, line.0, i)
    })
}

pub(crate) fn transition_arrow_typo(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let mut out = Vec::new();
    for (start, end) in scan::code_lines(b) {
        let first = skip_blanks(src, start, end);
        if keyword_at(src, first, end, "note") {
            continue;
        }
        let limit = src[start..end]
            .iter()
            .position(|&c| c == b':')
            .map_or(end, |colon| start + colon);
        let Some(at) = arrow_at(src, (start, end), first, limit) else {
            continue;
        };
        if scan::error_start_in(b, at, end + 1).is_none() {
            continue;
        }
        let span = Span {
            start: at,
            end: at + 2,
        };
        let mut found = row_diagnostic(row, row.summary.to_owned(), span, Vec::new());
        found.fixes.push(scan::safe_fix(
            "Replace -> with -->",
            vec![scan::replace_edit(at, at + 2, "-->")],
        ));
        out.push(found);
    }
    out
}

pub(crate) fn run(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    walk(&model.occurrences, row, &mut out);
    out
}

fn walk(statements: &[StatementOccurrence], row: &LintRule, out: &mut Vec<Diagnostic>) {
    let mut ids = BTreeSet::new();
    let mut transitions = BTreeSet::new();
    for s in statements {
        if let Some(body) = &s.body {
            if s.statement_count == 0 && row.code == "state/empty-composite" {
                out.push(super::common::row_diagnostic(
                    row,
                    row.summary.to_owned(),
                    s.span,
                    Vec::new(),
                ));
            }
            walk(body, row, out);
        }
        if s.id != 0 && !ids.insert(s.id) && row.code == "state/duplicate-state" {
            out.push(super::common::row_diagnostic(
                row,
                row.summary.to_owned(),
                s.span,
                Vec::new(),
            ));
        }
        if s.from == 0 {
            continue;
        }
        let duplicate = !transitions.insert((s.from, s.to, s.label));
        if row.code == "state/duplicate-transition" && duplicate
            || row.code == "state/self-transition" && s.from == s.to && !s.pseudostate
        {
            out.push(super::common::row_diagnostic(
                row,
                row.summary.to_owned(),
                s.span,
                Vec::new(),
            ));
        }
    }
}
#[cfg(test)]
#[path = "state_tests.rs"]
mod tests;
