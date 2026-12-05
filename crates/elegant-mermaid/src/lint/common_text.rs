//! The common rules about characters, entity codes, escapes, and reserved
//! words; `internal/lint/common_text.go` is the Go twin.

use crate::diag::{Diagnostic, Fix};
use crate::r#gen::lintrules::LintRule;
use crate::source::Span;

use super::common::{Block, row_diagnostic};
use super::scan::{
    code_lines, entity_decodes, error_start_in, html_entity, invisible, lookalike, mermaid_entity,
    nonstandard_space, removed_at, replace_edit, safe_fix,
};

const SEQUENCE: &str = "sequence";
const FLOWCHART: &str = "flowchart";

pub(crate) fn with_value(row: &LintRule, placeholder: &str, value: &str) -> String {
    row.summary.replacen(placeholder, value, 1)
}

fn char_name(c: char, name: &str) -> String {
    format!("U+{:04X} {name}", u32::from(c))
}

pub(crate) fn span(start: usize, end: usize) -> Span {
    Span { start, end }
}

pub(crate) fn diagnostic(row: &LintRule, message: String, at: Span, fixes: Vec<Fix>) -> Diagnostic {
    let mut d = row_diagnostic(row, message, at, Vec::new());
    d.fixes = fixes;
    d
}

pub(crate) fn error_from_here(b: &Block<'_>, at: usize, end: usize) -> bool {
    error_start_in(b, at, end + 1).is_some()
}

pub(crate) fn is_blank(c: u8) -> bool {
    c == b' ' || c == b'\t'
}

pub(crate) fn is_word_byte(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_'
}

fn code_runes(b: &Block<'_>, mut visit: impl FnMut(char, usize, usize, (usize, usize))) {
    for line in code_lines(b) {
        for (offset, c) in b.source[line.0..line.1].char_indices() {
            let at = line.0 + offset;
            if !removed_at(b, at) {
                visit(c, at, c.len_utf8(), line);
            }
        }
    }
}

pub(crate) fn invisible_character(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    code_runes(b, |c, at, size, line| {
        let Some(name) = invisible(c) else { return };
        if at == 0 && c == '\u{FEFF}' {
            return;
        }
        let fixes = if error_from_here(b, at, line.1) {
            vec![safe_fix(
                "Delete the invisible character",
                vec![replace_edit(at, at + size, "")],
            )]
        } else {
            Vec::new()
        };
        out.push(diagnostic(
            row,
            with_value(row, "CHAR", &char_name(c, name)),
            span(at, at + size),
            fixes,
        ));
    });
    out
}

pub(crate) fn nonstandard_space_rule(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    code_runes(b, |c, at, size, _| {
        let Some(name) = nonstandard_space(c) else {
            return;
        };
        if error_start_in(b, at, at + size).is_none() {
            return;
        }
        out.push(diagnostic(
            row,
            with_value(row, "CHAR", &char_name(c, name)),
            span(at, at + size),
            vec![safe_fix(
                "Replace it with a space",
                vec![replace_edit(at, at + size, " ")],
            )],
        ));
    });
    out
}

fn token_bounds(src: &[u8], at: usize, size: usize, line: (usize, usize)) -> (usize, usize) {
    let (mut start, mut end) = (at, at + size);
    while start > line.0 && !is_blank(src[start - 1]) {
        start -= 1;
    }
    while end < line.1 && !is_blank(src[end]) {
        end += 1;
    }
    (start, end)
}

fn inside_word(src: &[u8], at: usize, size: usize) -> bool {
    at > 0
        && src[at - 1].is_ascii_alphanumeric()
        && src.get(at + size).is_some_and(u8::is_ascii_alphanumeric)
}

fn lookalike_replacement(kind: Option<&str>, c: char, ascii: &'static str) -> &'static str {
    if kind != Some(SEQUENCE) {
        return ascii;
    }
    match c {
        '\u{2192}' | '\u{27F6}' | '\u{2794}' | '\u{279C}' => "->>",
        '\u{21D2}' | '\u{27F9}' | '\u{2194}' => "",
        _ => ascii,
    }
}

pub(crate) fn lookalike_punctuation(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let mut out = Vec::new();
    code_runes(b, |c, at, size, line| {
        let Some(l) = lookalike(c) else { return };
        if curly_quote_family(c).is_some() && inside_word(src, at, size) {
            return;
        }
        let (start, end) = token_bounds(src, at, size, line);
        if error_start_in(b, start, end + 1).is_none() {
            return;
        }
        let text = lookalike_replacement(b.kind, c, l.ascii);
        let fixes = if text.is_empty() {
            Vec::new()
        } else {
            vec![safe_fix(
                &format!("Replace it with {text}"),
                vec![replace_edit(at, at + size, text)],
            )]
        };
        out.push(diagnostic(
            row,
            with_value(row, "CHAR", &char_name(c, l.name)),
            span(at, at + size),
            fixes,
        ));
    });
    out
}

fn curly_quote_family(c: char) -> Option<u8> {
    match c {
        '\u{201C}' | '\u{201D}' | '\u{201E}' | '\u{201F}' => Some(b'"'),
        '\u{2018}' | '\u{2019}' | '\u{201A}' | '\u{201B}' => Some(b'\''),
        _ => None,
    }
}

fn is_label_opener(c: u8) -> bool {
    matches!(c, b'[' | b'(' | b'{' | b'|')
}

pub(crate) fn is_label_closer(c: u8) -> bool {
    matches!(c, b']' | b')' | b'}' | b'|')
}

fn closing_curly_quote(src: &str, from: usize, limit: usize, family: u8) -> Option<usize> {
    let bytes = src.as_bytes();
    src[from..limit].char_indices().find_map(|(offset, c)| {
        let end = from + offset + c.len_utf8();
        (curly_quote_family(c) == Some(family) && end < limit && is_label_closer(bytes[end]))
            .then_some(end)
    })
}

pub(crate) fn smart_quote_delimiters(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let mut out = Vec::new();
    for (start, end) in code_lines(b) {
        if error_from_here(b, start, end) {
            continue;
        }
        let mut i = start;
        while i + 1 < end {
            if !is_label_opener(src[i]) || removed_at(b, i) {
                i += 1;
                continue;
            }
            let quote = b.source[i + 1..end].chars().next();
            let family = quote.and_then(curly_quote_family);
            let close = match (quote, family) {
                (Some(q), Some(f)) => closing_curly_quote(b.source, i + 1 + q.len_utf8(), end, f),
                _ => None,
            };
            if let Some(close) = close {
                out.push(diagnostic(
                    row,
                    row.summary.to_owned(),
                    span(i + 1, close),
                    Vec::new(),
                ));
                i = close;
            } else {
                i += 1;
            }
        }
    }
    out
}

fn code_bytes(b: &Block<'_>, want: u8, mut visit: impl FnMut(usize, (usize, usize)) -> usize) {
    let src = b.source.as_bytes();
    for line in code_lines(b) {
        let mut i = line.0;
        while i < line.1 {
            if src[i] != want || removed_at(b, i) {
                i += 1;
                continue;
            }
            i = visit(i, line).max(i + 1);
        }
    }
}

fn is_hex_color(name: &str) -> bool {
    matches!(name.len(), 3 | 4 | 6 | 8) && name.bytes().all(|c| c.is_ascii_hexdigit())
}

fn after_ampersand(src: &[u8], at: usize) -> bool {
    at > 0 && src[at - 1] == b'&'
}

pub(crate) fn unknown_entity(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let mut out = Vec::new();
    let mut report = |code: &str, at: usize, end: usize| {
        out.push(diagnostic(
            row,
            with_value(row, "ENTITY", code),
            span(at, end),
            Vec::new(),
        ));
    };
    code_bytes(b, b'#', |at, _| {
        let Some((name, end)) = mermaid_entity(b.source, at) else {
            return at;
        };
        if after_ampersand(src, at) {
            return at;
        }
        let code = format!("#{name};");
        if !entity_decodes(&code) && !is_hex_color(name) {
            report(&code, at, end);
        }
        end
    });
    code_bytes(b, b'&', |at, _| {
        let Some((text, end)) = html_entity(b.source, at) else {
            return at;
        };
        let code = format!("&{text};");
        if !entity_decodes(&code) {
            report(&code, at, end);
        }
        end
    });
    out
}

const COMMON_ENTITY_NAMES: &[&str] = &[
    "quot", "amp", "lt", "gt", "nbsp", "apos", "num", "semi", "colon", "lpar", "rpar", "lsqb",
    "rsqb", "lbrack", "rbrack", "lcub", "rcub", "lbrace", "rbrace", "verbar", "vert", "copy",
    "reg", "trade", "hearts", "infin", "larr", "rarr", "harr", "uarr", "darr", "mdash", "ndash",
    "hellip", "laquo", "raquo", "ldquo", "rdquo", "lsquo", "rsquo", "bull", "middot", "deg",
    "plusmn", "times", "divide", "ne", "le", "ge", "euro", "pound", "yen", "cent", "sect", "para",
    "check", "cross",
];

pub(crate) fn entity_missing_semicolon(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let mut out = Vec::new();
    for opener in *b"#&" {
        code_bytes(b, opener, |at, line| {
            let mut end = at + 1;
            while end < line.1 && src[end].is_ascii_alphabetic() {
                end += 1;
            }
            if after_ampersand(src, at)
                || end < line.1 && (is_word_byte(src[end]) || src[end] == b';')
            {
                return at;
            }
            let name = &b.source[at + 1..end];
            if COMMON_ENTITY_NAMES.contains(&name) {
                out.push(diagnostic(
                    row,
                    with_value(row, "ENTITY", &format!("{}{name}", char::from(opener))),
                    span(at, end),
                    Vec::new(),
                ));
            }
            end
        });
    }
    out
}

pub(crate) fn html_entity_rule(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    code_bytes(b, b'&', |at, _| {
        let Some((text, end)) = html_entity(b.source, at) else {
            return at;
        };
        if !text.starts_with('#') {
            return at;
        }
        let code = format!("&{text};");
        if entity_decodes(&code) {
            out.push(diagnostic(
                row,
                with_value(row, "ENTITY", &code),
                span(at, end),
                Vec::new(),
            ));
        }
        end
    });
    out
}

fn backslash_entity(c: u8) -> Option<&'static str> {
    Some(match c {
        b'"' => "#quot;",
        b'\'' => "#39;",
        b'(' => "#40;",
        b')' => "#41;",
        b'[' => "#91;",
        b'{' => "#123;",
        b'}' => "#125;",
        b'|' => "#124;",
        b'#' => "#35;",
        b';' => "#59;",
        b'<' => "#lt;",
        b'>' => "#gt;",
        _ => return None,
    })
}

fn entity_fix_kind(kind: Option<&str>) -> bool {
    kind == Some(FLOWCHART)
}

fn quote_escape_owned(kind: Option<&str>) -> bool {
    matches!(kind, Some("flowchart" | "sequence" | "pie" | "swimlane"))
}

fn shape_or_arrow_backslash(src: &[u8], at: usize, limit: usize) -> bool {
    if at > 0 && matches!(src[at - 1], b'[' | b'|' | b'/' | b'-') {
        return true;
    }
    src[at + 1] == b'|' && at + 2 < limit && src[at + 2] == b'-'
}

fn break_tag_at(src: &[u8], at: usize, limit: usize) -> bool {
    ["<br>", "<br/>", "<br />"].iter().any(|tag| {
        src.get(at..at + tag.len()).is_some_and(|text| {
            at + tag.len() <= limit && text.eq_ignore_ascii_case(tag.as_bytes())
        })
    })
}

pub(crate) fn backslash_escape(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let mut out = Vec::new();
    code_bytes(b, b'\\', |at, line| {
        if at + 1 >= line.1 {
            return at;
        }
        let c = src[at + 1];
        if c == b'\\' || c == b'<' && break_tag_at(src, at + 1, line.1) {
            return at + 2;
        }
        let Some(code) = backslash_entity(c) else {
            return at;
        };
        if c == b'"' && quote_escape_owned(b.kind) || shape_or_arrow_backslash(src, at, line.1) {
            return at;
        }
        let fixes = if entity_fix_kind(b.kind) && error_from_here(b, at, line.1) {
            vec![safe_fix(
                &format!("Replace it with {code}"),
                vec![replace_edit(at, at + 2, code)],
            )]
        } else {
            Vec::new()
        };
        out.push(diagnostic(
            row,
            with_value(row, "CHAR", &char::from(c).to_string()),
            span(at, at + 2),
            fixes,
        ));
        at + 2
    });
    out
}

pub(crate) fn first_outside_quotes(
    src: &[u8],
    from: usize,
    limit: usize,
    want: u8,
) -> Option<usize> {
    let mut quoted = false;
    for (i, &c) in src.iter().enumerate().take(limit).skip(from) {
        if c == b'"' {
            quoted = !quoted;
        } else if c == want && !quoted {
            return Some(i);
        }
    }
    None
}

fn closes_entity(src: &str, from: usize, at: usize) -> bool {
    let bytes = src.as_bytes();
    for j in (from..at).rev() {
        match bytes[j] {
            b'#' => return mermaid_entity(src, j).is_some_and(|(_, end)| end == at + 1),
            c if !is_word_byte(c) => return false,
            _ => {}
        }
    }
    false
}

pub(crate) fn semicolon_in_text(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    if b.kind != Some(SEQUENCE) {
        return Vec::new();
    }
    let src = b.source.as_bytes();
    let mut out = Vec::new();
    for (start, end) in code_lines(b).into_iter().skip(1) {
        let Some(colon) = first_outside_quotes(src, start, end, b':') else {
            continue;
        };
        for (p, &c) in src.iter().enumerate().take(end).skip(colon + 1) {
            if c != b';' || closes_entity(b.source, colon + 1, p) || !error_from_here(b, p, end) {
                continue;
            }
            out.push(diagnostic(
                row,
                row.summary.to_owned(),
                span(p, p + 1),
                Vec::new(),
            ));
        }
    }
    out
}

struct ReservedSyntax {
    words: &'static [&'static str],
    edges: &'static [u8],
    brackets: bool,
    text_after: Option<u8>,
}

fn reserved_syntax(kind: Option<&str>) -> Option<ReservedSyntax> {
    Some(match kind? {
        FLOWCHART => ReservedSyntax {
            words: &[
                "end",
                "style",
                "class",
                "classDef",
                "linkStyle",
                "click",
                "subgraph",
                "graph",
                "flowchart",
                "call",
                "href",
                "interpolate",
            ],
            edges: b"-=.<&~",
            brackets: true,
            text_after: None,
        },
        "er" => ReservedSyntax {
            words: &["end"],
            edges: b"|}{o",
            brackets: false,
            text_after: None,
        },
        SEQUENCE => ReservedSyntax {
            words: &["end"],
            edges: b"-",
            brackets: false,
            text_after: Some(b':'),
        },
        _ => return None,
    })
}

#[derive(Default)]
struct NameScan {
    quoted: bool,
    depth: usize,
    piped: bool,
}

impl NameScan {
    fn step(&mut self, c: u8, brackets: bool) {
        match c {
            b'"' => self.quoted = !self.quoted,
            _ if self.quoted || !brackets => {}
            b'[' | b'(' | b'{' => self.depth += 1,
            b']' | b')' | b'}' if self.depth > 0 => self.depth -= 1,
            b'|' if self.depth == 0 => self.piped = !self.piped,
            _ => {}
        }
    }

    fn inside(&self) -> bool {
        self.quoted || self.depth > 0 || self.piped
    }
}

pub(crate) fn reserved_word(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let Some(syntax) = reserved_syntax(b.kind) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for (start, end) in code_lines(b).into_iter().skip(1) {
        if error_from_here(b, start, end) {
            out.extend(reserved_on_line(b, row, &syntax, (start, end)));
        }
    }
    out
}

fn reserved_on_line(
    b: &Block<'_>,
    row: &LintRule,
    syntax: &ReservedSyntax,
    line: (usize, usize),
) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let comment = super::common_source::first_pair_outside_quotes(src, line.0, line.1, b"%%");
    let end = comment.unwrap_or(line.1);
    let limit = syntax
        .text_after
        .and_then(|c| first_outside_quotes(src, line.0, end, c))
        .unwrap_or(end);
    let first = super::suppression::skip_blanks(src, line.0, limit);
    let mut out = Vec::new();
    let mut scan = NameScan::default();
    let mut i = first;
    while i < limit {
        if !is_word_byte(src[i]) || scan.inside() {
            scan.step(src[i], syntax.brackets);
            i += 1;
            continue;
        }
        let mut end = i;
        while end < limit && is_word_byte(src[end]) {
            end += 1;
        }
        let word = &b.source[i..end];
        let reserved = syntax.words.contains(&word);
        if i == first && reserved && !edge_follows(src, end, limit, syntax.edges) {
            return Vec::new();
        }
        if reserved {
            out.push(diagnostic(
                row,
                with_value(row, "TOKEN", word),
                span(i, end),
                Vec::new(),
            ));
        }
        i = end;
    }
    out
}

fn edge_follows(src: &[u8], at: usize, limit: usize, edges: &[u8]) -> bool {
    let at = super::suppression::skip_blanks(src, at, limit);
    at < limit && edges.contains(&src[at])
}

pub(crate) fn markdown_string_unquoted(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    if b.kind != Some(FLOWCHART) {
        return Vec::new();
    }
    let src = b.source.as_bytes();
    let mut out = Vec::new();
    for (start, end) in code_lines(b) {
        let mut i = start;
        while i + 1 < end {
            if !matches!(src[i], b'[' | b'(' | b'{') || src[i + 1] != b'`' || removed_at(b, i) {
                i += 1;
                continue;
            }
            let mut close = i + 2;
            while close < end && src[close] != b'`' {
                close += 1;
            }
            if close + 1 >= end || !is_label_closer(src[close + 1]) {
                i += 1;
                continue;
            }
            out.push(diagnostic(
                row,
                row.summary.to_owned(),
                span(i + 1, close + 1),
                Vec::new(),
            ));
            i = close + 1;
        }
    }
    out
}
