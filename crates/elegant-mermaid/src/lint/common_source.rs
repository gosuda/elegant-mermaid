//! The common rules about the shape of the source: the byte order mark,
//! comments, directives, the header, frontmatter fences, and indentation;
//! `internal/lint/common_source.go` is the Go twin.

use crate::diag::{Diagnostic, Edit};
use crate::r#gen::kinds::KINDS;
use crate::r#gen::lintrules::LintRule;

use super::common::Block;
use super::common_text::{diagnostic, error_from_here, is_blank, span, with_value};
use super::scan::{code_lines, removed_at, replace_edit, safe_fix};
use super::suppression::{Line, line_at, skip_blanks};

const BYTE_ORDER_MARK: &str = "\u{FEFF}";
const FENCE: &str = "---";
const COMMENT: &str = "%%";
const DIRECTIVE_CLOSE: &str = "}%%";
const MAX_HEADER_DISTANCE: usize = 2;
const MIN_FUZZY_HEADER_SIZE: usize = 4;

fn trim_end(src: &[u8], from: usize, mut end: usize) -> usize {
    while end > from && is_blank(src[end - 1]) {
        end -= 1;
    }
    end
}

fn has_prefix_at(src: &str, at: usize, limit: usize, want: &str) -> bool {
    src.as_bytes()
        .get(at..limit)
        .is_some_and(|rest| rest.starts_with(want.as_bytes()))
}

fn body_start(b: &Block<'_>) -> usize {
    b.frontmatter.map_or(0, |front| front.end)
}

pub(crate) fn byte_order_mark(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    if !b.source.starts_with(BYTE_ORDER_MARK) {
        return Vec::new();
    }
    let end = BYTE_ORDER_MARK.len();
    vec![diagnostic(
        row,
        row.summary.to_owned(),
        span(0, end),
        vec![safe_fix(
            "Remove the byte order mark",
            vec![replace_edit(0, end, "")],
        )],
    )]
}

fn line_terminator(src: &str, line: Line) -> &str {
    if line.next > line.end {
        &src[line.end..line.next]
    } else {
        "\n"
    }
}

pub(crate) fn first_pair_outside_quotes(
    src: &[u8],
    from: usize,
    limit: usize,
    pair: &[u8; 2],
) -> Option<usize> {
    let mut quoted = false;
    let mut i = from;
    while i + 1 < limit {
        if src[i] == b'"' {
            quoted = !quoted;
        } else if !quoted && src[i] == pair[0] && src[i + 1] == pair[1] {
            return Some(i);
        }
        i += 1;
    }
    None
}

pub(crate) fn inline_comment(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let mut out = Vec::new();
    for (start, end) in code_lines(b) {
        let first = skip_blanks(src, start, end);
        let Some(at) = first_pair_outside_quotes(src, first, end, b"%%") else {
            continue;
        };
        if at <= first || removed_at(b, at) || !error_from_here(b, at, end) {
            continue;
        }
        let message = row.summary.replacen("KIND", b.kind.unwrap_or(""), 1);
        let fixes = if at + 2 >= end || src[at + 2] != b'{' {
            let text = format!(
                "{}{}{}",
                &b.source[start..first],
                &b.source[at..trim_end(src, at, end)],
                line_terminator(b.source, line_at(src, start))
            );
            vec![safe_fix(
                "Move the comment to its own line",
                vec![
                    replace_edit(start, start, &text),
                    replace_edit(trim_end(src, first, at), end, ""),
                ],
            )]
        } else {
            Vec::new()
        };
        out.push(diagnostic(row, message, span(at, end), fixes));
    }
    out
}

fn foreign_marker(src: &[u8], at: usize, limit: usize) -> &'static str {
    if src
        .get(at..limit)
        .is_some_and(|rest| rest.starts_with(b"//"))
    {
        return "//";
    }
    let hash = at < limit
        && src[at] == b'#'
        && (at + 1 == limit || matches!(src[at + 1], b' ' | b'\t' | b'#' | b'!'));
    if hash { "#" } else { "" }
}

pub(crate) fn foreign_comment(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let mut out = Vec::new();
    for (start, end) in code_lines(b).into_iter().skip(1) {
        let first = skip_blanks(src, start, end);
        let marker = foreign_marker(src, first, end);
        if marker.is_empty() || !error_from_here(b, start, end) {
            continue;
        }
        let stop = first + marker.len();
        let fixes = if stop == end || src[stop] != b'{' {
            vec![safe_fix(
                &format!("Replace {marker} with %%"),
                vec![replace_edit(first, stop, COMMENT)],
            )]
        } else {
            Vec::new()
        };
        out.push(diagnostic(
            row,
            with_value(row, "MARKER", marker),
            span(first, stop),
            fixes,
        ));
    }
    out
}

fn body_lines(b: &Block<'_>) -> Vec<(Line, usize)> {
    let src = b.source.as_bytes();
    let mut out = Vec::new();
    let mut pos = body_start(b);
    while pos < src.len() {
        let line = line_at(src, pos);
        pos = line.next;
        out.push((line, skip_blanks(src, line.start, line.end)));
    }
    out
}

const DIRECTIVE_NAMES: &[&str] = &["init", "initialize", "config", "wrap"];

pub(crate) fn directive_as_comment(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let mut out = Vec::new();
    for (line, first) in body_lines(b) {
        if !has_prefix_at(b.source, first, line.end, COMMENT) {
            continue;
        }
        let brace = skip_blanks(src, first + 2, line.end);
        if brace == first + 2 || brace == line.end || src[brace] != b'{' {
            continue;
        }
        let word = skip_blanks(src, brace + 1, line.end);
        let mut end = word;
        while end < line.end && src[end].is_ascii_alphabetic() {
            end += 1;
        }
        if DIRECTIVE_NAMES.contains(&&b.source[word..end]) {
            out.push(diagnostic(
                row,
                row.summary.to_owned(),
                span(first, brace + 1),
                Vec::new(),
            ));
        }
    }
    out
}

pub(crate) fn directive_unterminated(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let mut out = Vec::new();
    for (line, first) in body_lines(b) {
        if !has_prefix_at(b.source, first, line.end, "%%{")
            || b.source[first..].contains(DIRECTIVE_CLOSE)
        {
            continue;
        }
        let end = trim_end(src, first, line.end);
        let body = &b.source[first + 2..end];
        let balanced = body.matches('{').count() == body.matches('}').count();
        let fixes = if balanced && body.ends_with('}') && error_from_here(b, line.start, line.end) {
            vec![safe_fix(
                "Add %% after the closing brace",
                vec![replace_edit(end, end, COMMENT)],
            )]
        } else {
            Vec::new()
        };
        out.push(diagnostic(
            row,
            row.summary.to_owned(),
            span(first, end),
            fixes,
        ));
    }
    out
}

fn header_token(src: &[u8], start: usize, end: usize) -> (usize, usize) {
    let first = skip_blanks(src, start, end);
    let mut stop = first;
    while stop < end && !is_blank(src[stop]) && src[stop] != b';' {
        stop += 1;
    }
    (first, stop)
}

fn header_texts() -> impl Iterator<Item = &'static str> {
    KINDS
        .iter()
        .flat_map(|kind| kind.headers.iter().map(|header| header.text))
}

fn trim_version_suffix(token: &str) -> &str {
    let Some(at) = token.rfind('-') else {
        return token;
    };
    let bytes = token.as_bytes();
    if at + 2 > bytes.len() || !bytes[at + 1].eq_ignore_ascii_case(&b'v') {
        return token;
    }
    let digits = &bytes[at + 2..];
    if digits.is_empty() || !digits.iter().all(u8::is_ascii_digit) {
        return token;
    }
    &token[..at]
}

fn header_distance(a: &[u8], b: &[u8]) -> usize {
    let fold = |c: u8| c.to_ascii_lowercase();
    let mut prev2 = vec![0; b.len() + 1];
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    let mut cur = vec![0; b.len() + 1];
    for i in 1..=a.len() {
        cur[0] = i;
        for j in 1..=b.len() {
            let cost = usize::from(fold(a[i - 1]) != fold(b[j - 1]));
            cur[j] = (prev[j] + 1).min(cur[j - 1] + 1).min(prev[j - 1] + cost);
            if i > 1
                && j > 1
                && fold(a[i - 1]) == fold(b[j - 2])
                && fold(a[i - 2]) == fold(b[j - 1])
            {
                cur[j] = cur[j].min(prev2[j - 2] + 1);
            }
        }
        std::mem::swap(&mut prev2, &mut prev);
        std::mem::swap(&mut prev, &mut cur);
    }
    prev[b.len()]
}

/// The header a misspelled token most likely means, whether the token only
/// differs from it in case or in a `-v<digits>` suffix, and whether the
/// guess is unique.
fn suggest_header(token: &str) -> Option<(&'static str, bool)> {
    for base in [token, trim_version_suffix(token)] {
        if let Some(header) = header_texts().find(|h| base.eq_ignore_ascii_case(h)) {
            return Some((header, true));
        }
    }
    if token.len() < MIN_FUZZY_HEADER_SIZE {
        return None;
    }
    let mut best = MAX_HEADER_DISTANCE + 1;
    let mut found = "";
    let mut unique = false;
    for header in header_texts() {
        let distance = header_distance(token.as_bytes(), header.as_bytes());
        if distance < best {
            (best, found, unique) = (distance, header, true);
        } else if distance == best && header != found {
            unique = false;
        }
    }
    unique.then_some((found, false))
}

pub(crate) fn header_misspelled(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let lines = code_lines(b);
    let Some(&(start, end)) = lines.first() else {
        return Vec::new();
    };
    if b.kind.is_some() || b.source.starts_with(BYTE_ORDER_MARK) {
        return Vec::new();
    }
    let (start, end) = header_token(b.source.as_bytes(), start, end);
    let token = &b.source[start..end];
    let Some((header, exact)) =
        suggest_header(token).filter(|&(h, _)| !token.is_empty() && token != h)
    else {
        return Vec::new();
    };
    let message = row
        .summary
        .replacen("TOKEN", token, 1)
        .replacen("HEADER", header, 1);
    let fixes = if exact {
        vec![safe_fix(
            &format!("Replace it with {header}"),
            vec![replace_edit(start, end, header)],
        )]
    } else {
        Vec::new()
    };
    vec![diagnostic(row, message, span(start, end), fixes)]
}

fn is_fence_line(src: &[u8], line: Line) -> bool {
    &src[line.start..trim_end(src, line.start, line.end)] == FENCE.as_bytes()
}

fn later_fence(src: &[u8], from: usize) -> Option<Line> {
    let mut pos = from;
    while pos < src.len() {
        let line = line_at(src, pos);
        pos = line.next;
        let start = skip_blanks(src, line.start, line.end);
        if &src[start..trim_end(src, start, line.end)] == FENCE.as_bytes() {
            return Some(line);
        }
    }
    None
}

fn later_unindented_fence(src: &[u8], from: usize) -> Option<Line> {
    let mut pos = from;
    while pos < src.len() {
        let line = line_at(src, pos);
        pos = line.next;
        if is_fence_line(src, line) {
            return Some(line);
        }
    }
    None
}

fn starts_with_header(src: &[u8], line: Line) -> bool {
    let (start, end) = header_token(src, line.start, line.end);
    let token = &src[start..end];
    KINDS.iter().any(|kind| {
        kind.headers.iter().any(|header| {
            token == header.text.as_bytes()
                || header.insensitive && token.eq_ignore_ascii_case(header.text.as_bytes())
        })
    })
}

pub(crate) fn frontmatter_unclosed(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let first = line_at(src, 0);
    if b.frontmatter.is_some()
        || !is_fence_line(src, first)
        || later_fence(src, first.next).is_some()
    {
        return Vec::new();
    }
    let mut fixes = Vec::new();
    let mut pos = first.next;
    while pos < src.len() {
        let line = line_at(src, pos);
        pos = line.next;
        if starts_with_header(src, line) {
            let text = format!("{FENCE}{}", line_terminator(b.source, first));
            fixes.push(safe_fix(
                "Insert a closing --- line",
                vec![replace_edit(line.start, line.start, &text)],
            ));
            break;
        }
    }
    vec![diagnostic(
        row,
        row.summary.to_owned(),
        span(0, FENCE.len()),
        fixes,
    )]
}

pub(crate) fn frontmatter_indented(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let first = line_at(src, 0);
    let open = skip_blanks(src, first.start, first.end);
    if b.frontmatter.is_some() || &src[open..trim_end(src, open, first.end)] != FENCE.as_bytes() {
        return Vec::new();
    }
    let Some(closing) = later_fence(src, first.next) else {
        return Vec::new();
    };
    let close_start = skip_blanks(src, closing.start, closing.end);
    let mut edits: Vec<Edit> = Vec::new();
    let mut at = span(closing.start, close_start + FENCE.len());
    if open > first.start {
        edits.push(replace_edit(0, open, ""));
        at = span(0, open + FENCE.len());
    }
    if close_start > closing.start {
        edits.push(replace_edit(closing.start, close_start, ""));
    }
    if edits.is_empty() {
        return Vec::new();
    }
    vec![diagnostic(
        row,
        row.summary.to_owned(),
        at,
        vec![safe_fix("Unindent the fences", edits)],
    )]
}

pub(crate) fn frontmatter_must_be_first(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    if b.frontmatter.is_some() {
        return Vec::new();
    }
    let src = b.source.as_bytes();
    let mut comments = String::new();
    let mut pos = 0;
    while pos < src.len() {
        let line = line_at(src, pos);
        let first = skip_blanks(src, line.start, line.end);
        if first < line.end {
            if !has_prefix_at(b.source, first, line.end, COMMENT) {
                return must_be_first_at(b, row, line, &comments);
            }
            comments.push_str(&b.source[line.start..line.next]);
        }
        pos = line.next;
    }
    Vec::new()
}

fn must_be_first_at(b: &Block<'_>, row: &LintRule, open: Line, comments: &str) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    if open.start == 0 || !is_fence_line(src, open) {
        return Vec::new();
    }
    let Some(closing) = later_unindented_fence(src, open.next) else {
        return Vec::new();
    };
    let fixes = if comments.is_empty() || closing.next > closing.end {
        let mut edits = vec![replace_edit(0, open.start, "")];
        if !comments.is_empty() {
            edits.push(replace_edit(closing.next, closing.next, comments));
        }
        vec![safe_fix("Move the frontmatter to the first line", edits)]
    } else {
        Vec::new()
    };
    vec![diagnostic(
        row,
        row.summary.to_owned(),
        span(open.start, open.start + FENCE.len()),
        fixes,
    )]
}

const INDENTATION_KINDS: &[&str] = &["mindmap", "kanban", "treeview", "treemap", "ishikawa"];

pub(crate) fn mixed_indentation(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    if !b.kind.is_some_and(|kind| INDENTATION_KINDS.contains(&kind)) {
        return Vec::new();
    }
    let src = b.source.as_bytes();
    let mut tabbed = Vec::new();
    let mut spaced = false;
    for (start, end) in code_lines(b).into_iter().skip(1) {
        let indent = &src[start..skip_blanks(src, start, end)];
        spaced = spaced || indent.contains(&b' ');
        if indent.contains(&b'\t') {
            tabbed.push((start, end));
        }
    }
    if !spaced {
        return Vec::new();
    }
    tabbed
        .into_iter()
        .map(|(start, end)| {
            let stop = skip_blanks(src, start, end);
            let spaces = b.source[start..stop].replace('\t', " ");
            diagnostic(
                row,
                row.summary.to_owned(),
                span(start, stop),
                vec![safe_fix(
                    "Replace each tab with one space",
                    vec![replace_edit(start, stop, &spaces)],
                )],
            )
        })
        .collect()
}
