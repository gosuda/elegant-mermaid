use super::common::{Block, row_diagnostic};
use super::scan;
use super::suppression::skip_blanks;
use crate::diag::{Diagnostic, Severity};
use crate::r#gen::lintrules::LintRule;
use crate::model::sequence::{Event, Model};
use crate::source::Span;
use std::collections::BTreeSet;

const UNTERMINATED: &str = "sequence/unterminated";

const ARROWS: [&str; 26] = [
    "->>", "<<->>", "-->>", "<<-->>", "->", "-->", "-x", "--x", "-)", "--)", "--|\\", "--|/",
    "--\\\\", "--//", "/|--", "\\|--", "//--", "\\\\--", "-|\\", "-|/", "-\\\\", "-//", "/|-",
    "\\|-", "//-", "\\\\-",
];

const OPENERS: [&str; 9] = [
    "loop", "rect", "opt", "alt", "par", "par_over", "critical", "break", "box",
];

const STATEMENT_WORDS: [&str; 28] = [
    "loop",
    "rect",
    "opt",
    "alt",
    "par",
    "par_over",
    "critical",
    "break",
    "box",
    "else",
    "and",
    "option",
    "end",
    "note",
    "title",
    "participant",
    "actor",
    "create",
    "destroy",
    "activate",
    "deactivate",
    "autonumber",
    "link",
    "links",
    "properties",
    "details",
    "acctitle",
    "accdescr",
];

/// A message line: the source participant, the offset after the arrow and
/// its activation marker, and the first colon after it.
struct Message<'a> {
    from: &'a str,
    target: usize,
    colon: Option<usize>,
}

fn is_word_byte(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_'
}

/// Whether `word`, written in lower case, starts at `src[at]` in any ASCII
/// case and ends before `limit` or a byte that is not a word byte.
pub(super) fn keyword_at(src: &[u8], at: usize, limit: usize, word: &str) -> bool {
    let end = at + word.len();
    end <= limit
        && src[at..end]
            .iter()
            .zip(word.bytes())
            .all(|(c, w)| c.to_ascii_lowercase() == w)
        && (end == limit || !is_word_byte(src[end]))
}

pub(super) fn keyword_in(
    src: &[u8],
    at: usize,
    limit: usize,
    words: &[&'static str],
) -> Option<&'static str> {
    words
        .iter()
        .copied()
        .find(|word| keyword_at(src, at, limit, word))
}

pub(super) fn trim_end(src: &[u8], from: usize, mut end: usize) -> usize {
    while end > from && matches!(src[end - 1], b' ' | b'\t') {
        end -= 1;
    }
    end
}

pub(super) fn quoted(src: &[u8], from: usize, at: usize) -> bool {
    src[from..at].iter().filter(|&&c| c == b'"').count() % 2 == 1
}

fn glued_byte(c: u8) -> bool {
    c == b'"' || c >= 0x80 || is_word_byte(c)
}

/// The first double-quoted text on the line whose closing quote runs into
/// more text, from its opening quote to the last quote of that run.
fn glued_quote(src: &[u8], start: usize, end: usize) -> Option<Span> {
    let mut open = None;
    for i in start..end {
        if src[i] != b'"' {
            continue;
        }
        let Some(first) = open else {
            open = Some(i);
            continue;
        };
        if i + 1 < end && glued_byte(src[i + 1]) {
            let last = (i + 1..end)
                .take_while(|&j| !matches!(src[j], b' ' | b'\t'))
                .filter(|&j| src[j] == b'"')
                .last()
                .unwrap_or(i);
            return Some(Span {
                start: first,
                end: last + 1,
            });
        }
        open = None;
    }
    None
}

pub(super) fn label_double_in_double(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    scan::code_lines(b)
        .into_iter()
        .filter_map(|(start, end)| {
            let span = glued_quote(src, start, end)?;
            scan::error_start_in(b, span.start, end + 1)?;
            Some(row_diagnostic(
                row,
                row.summary.to_owned(),
                span,
                Vec::new(),
            ))
        })
        .collect()
}

fn arrow_at(src: &[u8], at: usize, limit: usize) -> usize {
    ARROWS
        .iter()
        .find(|arrow| src[at..limit].starts_with(arrow.as_bytes()))
        .map_or(0, |arrow| arrow.len())
}

fn message_at(source: &str, start: usize, end: usize) -> Option<Message<'_>> {
    let src = source.as_bytes();
    let first = skip_blanks(src, start, end);
    if keyword_in(src, first, end, &STATEMENT_WORDS).is_some() {
        return None;
    }
    let at = (first..end).find(|&at| arrow_at(src, at, end) > 0)?;
    let from = &source[first..trim_end(src, first, at)];
    let mut target = at + arrow_at(src, at, end);
    if target < end && matches!(src[target], b'+' | b'-') {
        target += 1;
    }
    let colon = src[target..end]
        .iter()
        .position(|&c| c == b':')
        .map(|colon| colon + target);
    (!from.is_empty()).then_some(Message {
        from,
        target,
        colon,
    })
}

fn alias_at(text: &str) -> usize {
    let bytes = text.as_bytes();
    (0..bytes.len().saturating_sub(3))
        .find(|&i| {
            matches!(bytes[i], b' ' | b'\t')
                && bytes[i + 1].eq_ignore_ascii_case(&b'a')
                && bytes[i + 2].eq_ignore_ascii_case(&b's')
                && matches!(bytes[i + 3], b' ' | b'\t')
        })
        .unwrap_or(bytes.len())
}

fn declared(source: &str, mut at: usize, end: usize) -> Option<&str> {
    let src = source.as_bytes();
    if keyword_at(src, at, end, "create") {
        at = skip_blanks(src, at + "create".len(), end);
    }
    let keyword = keyword_in(src, at, end, &["participant", "actor"])?;
    let mut rest = &source[at + keyword.len()..end];
    rest = &rest[..alias_at(rest)];
    if let Some(metadata) = rest.find("@{") {
        rest = &rest[..metadata];
    }
    let name = rest.trim_matches([' ', '\t']);
    (!name.is_empty()).then_some(name)
}

fn known_names<'a>(source: &'a str, lines: &[(usize, usize)]) -> BTreeSet<&'a str> {
    let src = source.as_bytes();
    let mut known = BTreeSet::new();
    for &(start, end) in lines {
        if let Some(name) = declared(source, skip_blanks(src, start, end), end) {
            known.insert(name);
            continue;
        }
        let Some(message) = message_at(source, start, end) else {
            continue;
        };
        let Some(colon) = message.colon else {
            continue;
        };
        known.insert(message.from);
        let target = skip_blanks(src, message.target, colon);
        known.insert(&source[target..trim_end(src, target, colon)]);
    }
    known
}

fn colon_at(source: &str, start: usize, end: usize, known: &BTreeSet<&str>) -> Option<usize> {
    let Some(blank) = source.as_bytes()[start..end]
        .iter()
        .position(|c| matches!(c, b' ' | b'\t'))
    else {
        return Some(end);
    };
    (known.contains(&source[start..start + blank]) && !known.contains(&source[start..end]))
        .then_some(start + blank)
}

pub(crate) fn message_colon_missing(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let lines = scan::code_lines(b);
    let mut known = None;
    let mut out = Vec::new();
    for &(line_start, line_end) in &lines {
        let Some(message) = message_at(b.source, line_start, line_end) else {
            continue;
        };
        if message.colon.is_some() || src[line_start..line_end].contains(&b';') {
            continue;
        }
        let start = skip_blanks(src, message.target, line_end);
        let end = trim_end(src, start, line_end);
        if start == end || scan::error_start_in(b, message.target, line_end + 1).is_none() {
            continue;
        }
        let known = known.get_or_insert_with(|| known_names(b.source, &lines));
        let mut found =
            row_diagnostic(row, row.summary.to_owned(), Span { start, end }, Vec::new());
        if let Some(at) = colon_at(b.source, start, end, known) {
            found.fixes.push(scan::safe_fix(
                &format!("Insert : after {}", &b.source[start..at]),
                vec![scan::replace_edit(at, at, ":")],
            ));
        }
        out.push(found);
    }
    out
}

pub(crate) fn block_unclosed(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let mut out = Vec::new();
    for unterminated in b
        .syntax
        .iter()
        .filter(|d| d.severity == Severity::Error && d.code == UNTERMINATED)
    {
        let start = unterminated.span.start;
        let Some(opener) = keyword_in(src, start, src.len(), &OPENERS) else {
            continue;
        };
        let span = Span {
            start,
            end: start + opener.len(),
        };
        let mut found = row_diagnostic(row, row.summary.to_owned(), span, Vec::new());
        if let Some(closers) = closers(b, start) {
            found.fixes.push(scan::safe_fix(
                "Append end for each open block",
                vec![scan::replace_edit(src.len(), src.len(), &closers)],
            ));
        }
        out.push(found);
    }
    out
}

/// A block still open at the end: the start of its line, the end of the
/// line's indentation, and its opening keyword.
struct Opened {
    line: usize,
    indent: usize,
    keyword: usize,
}

/// The blocks still open at the end, outermost first; a `;` separates
/// statements on one line, as in the lexer.
fn open_blocks(b: &Block<'_>) -> Vec<Opened> {
    let src = b.source.as_bytes();
    let mut open = Vec::new();
    for (start, end) in scan::code_lines(b) {
        let indent = skip_blanks(src, start, end);
        let mut at = start;
        while at <= end {
            let stop = src[at..end]
                .iter()
                .position(|&c| c == b';')
                .map_or(end, |stop| at + stop);
            let first = skip_blanks(src, at, stop);
            if keyword_in(src, first, stop, &OPENERS).is_some() {
                open.push(Opened {
                    line: start,
                    indent,
                    keyword: first,
                });
            } else if keyword_at(src, first, stop, "end") {
                open.pop();
            }
            at = stop + 1;
        }
    }
    open
}

fn closers(b: &Block<'_>, innermost: usize) -> Option<String> {
    let open = open_blocks(b);
    if open.last().map(|opened| opened.keyword) != Some(innermost) {
        return None;
    }
    let newline = if b.source.ends_with("\r\n") {
        "\r\n"
    } else {
        "\n"
    };
    let terminated = b.source.ends_with('\n');
    let mut text = String::new();
    for opened in open.iter().rev() {
        if !terminated {
            text.push_str(newline);
        }
        text.push_str(&b.source[opened.line..opened.indent]);
        text.push_str("end");
        if terminated {
            text.push_str(newline);
        }
    }
    Some(text)
}

pub(crate) fn note_position_of(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let mut out = Vec::new();
    for (start, end) in scan::code_lines(b) {
        let at = skip_blanks(src, start, end);
        if !keyword_at(src, at, end, "note") {
            continue;
        }
        let side = skip_blanks(src, at + "note".len(), end);
        let Some(word) = keyword_in(src, side, end, &["left", "right"]) else {
            continue;
        };
        let next = skip_blanks(src, side + word.len(), end);
        if side == at + "note".len()
            || next == side + word.len()
            || next == end
            || keyword_at(src, next, end, "of")
            || scan::error_start_in(b, side, end + 1).is_none()
        {
            continue;
        }
        let written = &b.source[side..side + word.len()];
        let span = Span {
            start: side,
            end: side + word.len(),
        };
        let mut found = row_diagnostic(row, row.summary.to_owned(), span, Vec::new());
        found.fixes.push(scan::safe_fix(
            &format!("Replace {written} with {written} of"),
            vec![scan::replace_edit(
                span.start,
                span.end,
                &format!("{written} of"),
            )],
        ));
        out.push(found);
    }
    out
}

pub(crate) fn duplicate_participant(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for declaration in &model.declarations {
        if !seen.insert(declaration.id.as_str()) {
            out.push(super::common::row_diagnostic(
                row,
                row.summary.to_owned(),
                declaration.span,
                Vec::new(),
            ));
        }
    }
    out
}

pub(crate) fn prefer_explicit_participants(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let mut seen = vec![false; model.actors.len()];
    let mut out = Vec::new();
    for event in &model.events {
        let Event::Message(message) = event else {
            continue;
        };
        for index in [message.from, message.to] {
            if seen[index] {
                continue;
            }
            seen[index] = true;
            let actor = &model.actors[index];
            let declared = model.declarations.iter().any(|declaration| {
                declaration.id == actor.id && declaration.span.start < message.span.start
            });
            if !declared {
                out.push(super::common::row_diagnostic(
                    row,
                    row.summary.to_owned(),
                    actor.span,
                    Vec::new(),
                ));
            }
        }
    }
    out
}

pub(crate) fn no_activate_without_deactivate(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let mut stacks: Vec<Vec<Span>> = vec![Vec::new(); model.actors.len()];
    let mut spans = Vec::new();
    for activation in &model.activation_history {
        let stack = &mut stacks[activation.actor];
        if activation.open {
            stack.push(activation.span);
        } else if stack.pop().is_none() {
            spans.push(activation.span);
        }
    }
    for stack in stacks {
        spans.extend(stack);
    }
    spans.sort_by_key(|span| span.start);
    spans
        .into_iter()
        .map(|span| super::common::row_diagnostic(row, row.summary.to_owned(), span, Vec::new()))
        .collect()
}

/// Checks `(code, source, findings, fixed)` rows of the UML text rules: the
/// number of findings with the code, and the safe-fix result, where an empty
/// `fixed` means the source stays unchanged.
#[cfg(test)]
pub(super) fn check_text_cases(cases: &[(&str, &str, usize, &str)]) {
    let config = crate::options::LintConfig::default();
    for &(code, source, want, fixed) in cases {
        let document = crate::document::parse(source);
        let got = super::engine::lint_document(&document, &config)
            .iter()
            .filter(|d| d.code == code)
            .count();
        assert_eq!(got, want, "{code}: {source:?}");
        let after =
            super::engine::apply_fixes(source.as_bytes(), &config, crate::diag::FixSafety::Safe);
        let expected = if fixed.is_empty() { source } else { fixed };
        assert_eq!(after.text, expected, "{code}: {source:?}");
    }
}

#[cfg(test)]
#[path = "sequence_test.rs"]
mod tests;
