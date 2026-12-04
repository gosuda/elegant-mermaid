//! The flowchart rules that read the block text instead of the resolved
//! model. `internal/lint/flowchart_text.go` is the Go twin.

use std::collections::BTreeSet;

use crate::diag::{Diagnostic, Fix, Severity};
use crate::r#gen::lintrules::LintRule;
use crate::source::Span;

use super::common::{Block, row_diagnostic};
use super::scan::{code_lines, error_start_in, replace_edit, safe_fix};
use super::suppression::line_at;

const MIXED_BRACKETS: &str = "flowchart/node-mixed-brackets";
const UPPER_DIRECTIONS: [&str; 5] = ["TB", "TD", "BT", "RL", "LR"];
const LABEL_BRACKETS: [(&str, &str); 14] = [
    ("(((", ")))"),
    ("((", "))"),
    ("([", "])"),
    ("[[", "]]"),
    ("[(", ")]"),
    ("{{", "}}"),
    ("[/", "/]"),
    ("[\\", "\\]"),
    ("(-", "-)"),
    ("[", "]"),
    ("(", ")"),
    ("{", "}"),
    (">", "]"),
    ("|", "|"),
];

#[derive(Default)]
struct LabelState {
    depth: usize,
    quoted: bool,
    piped: bool,
}

impl LabelState {
    fn bare(&self) -> bool {
        self.depth == 0 && !self.quoted && !self.piped
    }

    fn step(&mut self, c: u8) {
        if self.quoted {
            self.quoted = c != b'"';
            return;
        }
        match c {
            b'"' => self.quoted = true,
            b'[' | b'(' | b'{' => self.depth += 1,
            b']' | b')' | b'}' => self.depth = self.depth.saturating_sub(1),
            b'|' if self.depth == 0 => self.piped = !self.piped,
            _ => {}
        }
    }
}

fn is_blank(c: u8) -> bool {
    c == b' ' || c == b'\t'
}

fn is_stroke(c: u8) -> bool {
    matches!(c, b'-' | b'=' | b'.')
}

fn skip_blanks(src: &[u8], mut from: usize, limit: usize) -> usize {
    while from < limit && is_blank(src[from]) {
        from += 1;
    }
    from
}

fn trim_end(src: &[u8], from: usize, mut end: usize) -> usize {
    while end > from && is_blank(src[end - 1]) {
        end -= 1;
    }
    end
}

fn has_prefix_at(src: &[u8], at: usize, limit: usize, want: &str) -> bool {
    at + want.len() <= limit && &src[at..at + want.len()] == want.as_bytes()
}

pub(super) fn line_around(src: &[u8], at: usize) -> (usize, usize) {
    let mut start = at;
    while start > 0 && src[start - 1] != b'\n' && src[start - 1] != b'\r' {
        start -= 1;
    }
    (start, line_at(src, at).end)
}

fn anchored_before(b: &Block<'_>, lines: &[(usize, usize)], i: usize, from: usize) -> bool {
    let to = lines.get(i + 1).map_or(b.source.len() + 1, |line| line.0);
    error_start_in(b, from, to).is_some()
}

fn quote_fix(title: &str, source: &str, span: Span) -> Vec<Fix> {
    let quoted = format!("\"{}\"", &source[span.start..span.end]);
    vec![safe_fix(
        title,
        vec![replace_edit(span.start, span.end, &quoted)],
    )]
}

fn plain(row: &LintRule, span: Span) -> Diagnostic {
    row_diagnostic(row, row.summary.to_owned(), span, Vec::new())
}

/// The quoted-label trailing texts on lines that hold no syntax error.
pub(crate) fn trailing_texts(b: &Block<'_>, spans: &[Span], row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    spans
        .iter()
        .filter(|span| {
            let (start, end) = line_around(src, span.start);
            error_start_in(b, start, end + 1).is_none()
        })
        .map(|span| plain(row, *span))
        .collect()
}

pub(crate) fn prefer_flowchart(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    if b.source.get(b.header.start..b.header.end) != Some("graph") {
        return Vec::new();
    }
    vec![plain(row, b.header)]
}

pub(crate) fn require_direction(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let at = skip_blanks(src, b.header.end, src.len());
    if at < src.len() && !matches!(src[at], b'\r' | b'\n' | b';') {
        return Vec::new();
    }
    vec![plain(row, b.header)]
}

fn stroke_start(src: &[u8], line_start: usize, at: usize) -> bool {
    matches!(src[at], b'-' | b'=')
        && (at == line_start || !matches!(src[at - 1], b'-' | b'=' | b'.' | b'<'))
}

pub(crate) fn spaced_arrows(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let lines = code_lines(b);
    let mut out = Vec::new();
    for (i, &(start, end)) in lines.iter().enumerate() {
        let mut state = LabelState::default();
        let mut at = start;
        while at < end {
            if state.bare()
                && stroke_start(src, start, at)
                && let Some((span, joined)) = spaced_arrow_at(src, at, end)
                && anchored_before(b, &lines, i, at)
            {
                let mut diagnostic = plain(row, span);
                if let Some(joined) = joined {
                    diagnostic.fixes = vec![safe_fix(
                        "Join the arrow",
                        vec![replace_edit(span.start, span.end, &joined)],
                    )];
                }
                out.push(diagnostic);
                at = span.end - 1;
            }
            state.step(src[at]);
            at += 1;
        }
    }
    out
}

fn spaced_arrow_at(src: &[u8], at: usize, end: usize) -> Option<(Span, Option<String>)> {
    let (mut strokes, mut runs, mut split, mut mixed) = (0usize, 0usize, false, false);
    let mut i = at;
    loop {
        while i < end && matches!(src[i], b'-' | b'=') {
            strokes += 1;
            mixed = mixed || src[i] != src[at];
            i += 1;
        }
        let next = skip_blanks(src, i, end);
        split = split || next > i;
        if next < end && src[next] == b'>' {
            if strokes < 2 || !split && !mixed {
                return None;
            }
            let joined = (!mixed && (strokes == 2 || runs == 0)).then(|| {
                let mut text = char::from(src[at]).to_string().repeat(strokes);
                text.push('>');
                text
            });
            return Some((
                Span {
                    start: at,
                    end: next + 1,
                },
                joined,
            ));
        }
        if next == i || next == end || !matches!(src[next], b'-' | b'=') {
            return None;
        }
        i = next;
        runs += 1;
    }
}

pub(crate) fn reversed_arrows(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let lines = code_lines(b);
    let mut out = Vec::new();
    for (i, &(start, end)) in lines.iter().enumerate() {
        let mut state = LabelState::default();
        for at in start..end {
            if state.bare()
                && src[at] == b'<'
                && (at == start || !(is_stroke(src[at - 1]) || src[at - 1] == b'<'))
                && let Some(stop) = reversed_arrow_at(src, at, end)
                && anchored_before(b, &lines, i, at)
            {
                out.push(plain(
                    row,
                    Span {
                        start: at,
                        end: stop,
                    },
                ));
            }
            state.step(src[at]);
        }
    }
    out
}

fn reversed_arrow_at(src: &[u8], at: usize, end: usize) -> Option<usize> {
    let mut run = at + 1;
    while run < end && is_stroke(src[run]) {
        run += 1;
    }
    if run - at - 1 < 2 || run < end && src[run] == b'>' {
        return None;
    }
    if (run + 1..end).any(|k| src[k] == b'>' && is_stroke(src[k - 1])) {
        return None;
    }
    Some(run)
}

fn error_starts(b: &Block<'_>, accept: fn(u8) -> bool) -> Vec<usize> {
    let src = b.source.as_bytes();
    b.syntax
        .iter()
        .filter(|d| d.severity == Severity::Error && d.span.start < src.len())
        .map(|d| d.span.start)
        .filter(|&at| accept(src[at]))
        .collect()
}

fn quoted_labels(
    b: &Block<'_>,
    row: &LintRule,
    title: &str,
    anchors: Vec<usize>,
    find: fn(&[u8], usize) -> Option<Span>,
) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for at in anchors {
        let Some(label) = find(src, at) else {
            continue;
        };
        if !seen.insert(label.start) {
            continue;
        }
        let mut diagnostic = plain(row, label);
        if !src[label.start..label.end]
            .iter()
            .any(|&c| c == b'"' || c == b'\\')
        {
            diagnostic.fixes = quote_fix(title, b.source, label);
        }
        out.push(diagnostic);
    }
    out
}

pub(crate) fn piped_edge_labels(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let anchors = error_starts(b, |c| c == b'|');
    quoted_labels(b, row, "Quote the edge label", anchors, piped_label)
}

fn link_ends_before(src: &[u8], line_start: usize, pipe: usize) -> bool {
    let mut k = pipe;
    while k > line_start && is_blank(src[k - 1]) {
        k -= 1;
    }
    if k == line_start {
        return false;
    }
    match src[k - 1] {
        b'>' | b'-' | b'=' | b'.' => true,
        b'o' | b'x' => k - 1 > line_start && is_stroke(src[k - 2]),
        _ => false,
    }
}

fn piped_label(src: &[u8], at: usize) -> Option<Span> {
    let (start, end) = line_around(src, at);
    let mut state = LabelState::default();
    let (mut open, mut inner) = (None, false);
    for i in start..at {
        if src[i] == b'|' && state.depth == 0 && !state.quoted {
            if link_ends_before(src, start, i) {
                open = Some(i);
                inner = false;
            } else {
                inner = inner || open.is_some();
            }
        }
        state.step(src[i]);
    }
    let open = open?;
    if !inner || state.depth != 0 || state.quoted {
        return None;
    }
    let mut closing = at;
    loop {
        let mut k = closing + 1;
        while k < end && !b" \t|;&-=>.".contains(&src[k]) {
            k += 1;
        }
        if k >= end || src[k] != b'|' {
            return Some(Span {
                start: open + 1,
                end: closing,
            });
        }
        closing = k;
    }
}

pub(crate) fn dashed_edge_labels(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let anchors = error_starts(b, |c| c == b'-' || c == b'=');
    quoted_labels(b, row, "Quote the edge label", anchors, dashed_label)
}

fn stroke_run(src: &[u8], at: usize, end: usize, stroke: u8) -> usize {
    src[at..end].iter().take_while(|&&c| c == stroke).count()
}

fn edge_text_opener(src: &[u8], line_start: usize, at: usize, end: usize, stroke: u8) -> bool {
    at > line_start
        && is_blank(src[at - 1])
        && stroke_run(src, at, end, stroke) == 2
        && at + 2 < end
        && is_blank(src[at + 2])
}

fn closes_edge_text(src: &[u8], after: usize, end: usize, run: usize) -> bool {
    if run >= 3 || after < end && src[after] == b'>' {
        return true;
    }
    after < end
        && matches!(src[after], b'x' | b'o')
        && (after + 1 == end || is_blank(src[after + 1]))
}

fn dashed_label(src: &[u8], at: usize) -> Option<Span> {
    let stroke = src[at];
    let (start, end) = line_around(src, at);
    let inner = stroke_run(src, at, end, stroke);
    if inner < 2 || at > start && src[at - 1] == stroke {
        return None;
    }
    let mut state = LabelState::default();
    let mut open = None;
    for i in start..at {
        if state.bare() && edge_text_opener(src, start, i, end, stroke) {
            open = Some(i + 2);
        }
        state.step(src[i]);
    }
    let open = open?;
    if !state.bare() {
        return None;
    }
    let mut i = at + inner;
    while i < end {
        if src[i] != stroke {
            i += 1;
            continue;
        }
        let run = stroke_run(src, i, end, stroke);
        if closes_edge_text(src, i + run, end, run) {
            let from = skip_blanks(src, open, i);
            return Some(Span {
                start: from,
                end: trim_end(src, from, i),
            });
        }
        i += run;
    }
    None
}

pub(crate) fn bracketed_labels(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let anchors = b
        .syntax
        .iter()
        .filter(|d| d.code == MIXED_BRACKETS)
        .map(|d| d.span.start)
        .filter(|&at| at < src.len() && b"()[]{}|".contains(&src[at]))
        .collect();
    quoted_labels(b, row, "Quote the node label", anchors, bracketed_label)
}

fn bracket_at(src: &[u8], at: usize) -> Option<(&'static str, &'static str)> {
    LABEL_BRACKETS
        .into_iter()
        .find(|(open, _)| has_prefix_at(src, at, src.len(), open))
}

fn find_from(src: &[u8], from: usize, end: usize, needle: &str) -> Option<usize> {
    src.get(from..end)?
        .windows(needle.len())
        .position(|window| window == needle.as_bytes())
}

fn label_opening(src: &[u8], at: usize) -> Option<(usize, (&'static str, &'static str))> {
    let (start, end) = line_around(src, at);
    let mut i = start;
    while i <= at && i < end {
        if src[i] == b'>' && i > start && is_stroke(src[i - 1]) {
            i += 1;
            continue;
        }
        let Some(pair) = bracket_at(src, i) else {
            i += 1;
            continue;
        };
        if let Some(offset) = find_from(src, i + pair.0.len(), end, pair.1) {
            let finish = i + pair.0.len() + offset + pair.1.len();
            if finish <= at {
                i = finish;
                continue;
            }
        }
        return Some((i, pair));
    }
    None
}

fn opener_of(c: u8) -> u8 {
    match c {
        b')' => b'(',
        b']' => b'[',
        _ => b'{',
    }
}

fn label_closer(src: &[u8], from: usize, end: usize, closer: &str) -> Option<usize> {
    let mut nested = Vec::new();
    for i in from..end {
        if nested.is_empty() && has_prefix_at(src, i, end, closer) {
            return Some(i);
        }
        match src[i] {
            c @ (b'(' | b'[' | b'{') => nested.push(c),
            c @ (b')' | b']' | b'}') => {
                if nested.last() != Some(&opener_of(c)) {
                    return None;
                }
                nested.pop();
            }
            _ => {}
        }
    }
    None
}

fn bracketed_label(src: &[u8], at: usize) -> Option<Span> {
    let (open, (opener, closer)) = label_opening(src, at)?;
    if opener == "|" {
        return None;
    }
    let start = open + opener.len();
    let (_, end) = line_around(src, at);
    let stop = label_closer(src, start, end, closer)?;
    (at >= start && at < stop).then_some(Span { start, end: stop })
}

pub(crate) fn direction_case(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let mut out: Vec<Diagnostic> = lowercase_direction(b, row, b.header.end)
        .into_iter()
        .collect();
    for (start, end) in code_lines(b) {
        let first = skip_blanks(src, start, end);
        if has_prefix_at(src, first, end, "direction") {
            out.extend(lowercase_direction(b, row, first + "direction".len()));
        }
    }
    out
}

fn lowercase_direction(b: &Block<'_>, row: &LintRule, after: usize) -> Option<Diagnostic> {
    let src = b.source.as_bytes();
    let end = line_at(src, after).end;
    let start = skip_blanks(src, after, end);
    let mut stop = start;
    while stop < end && src[stop].is_ascii_alphabetic() {
        stop += 1;
    }
    if start == after || stop == start || stop < end && !is_blank(src[stop]) && src[stop] != b';' {
        return None;
    }
    let word = &b.source[start..stop];
    let upper = word.to_ascii_uppercase();
    if upper == word || !UPPER_DIRECTIONS.contains(&upper.as_str()) {
        return None;
    }
    error_start_in(b, start, stop)?;
    let mut diagnostic = plain(row, Span { start, end: stop });
    diagnostic.fixes = vec![safe_fix(
        "Write the direction in uppercase",
        vec![replace_edit(start, stop, &upper)],
    )];
    Some(diagnostic)
}
