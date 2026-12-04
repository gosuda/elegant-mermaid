//! The shared source scanner of the text rules: the lines a parser reads,
//! the syntax errors a rule can anchor to, entity codes, look-alike
//! characters, and the safe-fix builder. `internal/lint/scan.go` is the Go
//! twin; both MUST give the same answers byte for byte.

use crate::diag::{Edit, Fix, FixSafety, Severity};
use crate::source::Span;

use super::common::Block;

/// The nonblank lines whose first nonblank byte the preprocessor keeps, as
/// `(start, end)` without the line ending: frontmatter, directives, and
/// comment lines are left out.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the text rules of the lint lanes call it")
)]
pub(crate) fn code_lines(b: &Block<'_>) -> Vec<(usize, usize)> {
    let bytes = b.source.as_bytes();
    super::suppression::lines(b.source)
        .into_iter()
        .filter(|&(start, end)| {
            let first = super::suppression::skip_blanks(bytes, start, end);
            first < end && !removed_at(b, first)
        })
        .collect()
}

/// Whether the byte lies in the frontmatter, a directive, or a comment line.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the text rules of the lint lanes call it")
)]
pub(crate) fn removed_at(b: &Block<'_>, pos: usize) -> bool {
    b.removed
        .iter()
        .any(|span| pos >= span.start && pos < span.end)
}

/// The start of the first error-severity syntax diagnostic whose span
/// starts in `from..to`.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the text rules of the lint lanes call it")
)]
pub(crate) fn error_start_in(b: &Block<'_>, from: usize, to: usize) -> Option<usize> {
    b.syntax
        .iter()
        .find(|d| d.severity == Severity::Error && d.span.start >= from && d.span.start < to)
        .map(|d| d.span.start)
}

fn is_word_byte(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_'
}

/// Reads the upstream entity token `#\w+;` at `src[at]`, where `\w` is an
/// ASCII letter, digit, or underscore, and returns the name and the offset
/// after the semicolon.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the text rules of the lint lanes call it")
)]
pub(crate) fn mermaid_entity(src: &str, at: usize) -> Option<(&str, usize)> {
    let bytes = src.as_bytes();
    if bytes.get(at) != Some(&b'#') {
        return None;
    }
    let mut end = at + 1;
    while end < bytes.len() && is_word_byte(bytes[end]) {
        end += 1;
    }
    if end == at + 1 || bytes.get(end) != Some(&b';') {
        return None;
    }
    Some((&src[at + 1..end], end + 1))
}

/// Whether the renderer turns `#name;` into a character.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the text rules of the lint lanes call it")
)]
pub(crate) fn entity_decodes(name: &str) -> bool {
    let code = format!("#{name};");
    crate::syntax::entities::decode_entities(&code) != code
}

/// Reads `&name;`, `&#digits;`, or `&#xhex;` at `src[at]` and returns the
/// text between `&` and `;` and the offset after the semicolon.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the text rules of the lint lanes call it")
)]
pub(crate) fn html_entity(src: &str, at: usize) -> Option<(&str, usize)> {
    let bytes = src.as_bytes();
    if bytes.get(at) != Some(&b'&') {
        return None;
    }
    let mut start = at + 1;
    let digits: fn(&u8) -> bool = if bytes.get(start) == Some(&b'#') {
        start += 1;
        if matches!(bytes.get(start), Some(b'x' | b'X')) {
            start += 1;
            u8::is_ascii_hexdigit
        } else {
            u8::is_ascii_digit
        }
    } else {
        u8::is_ascii_alphanumeric
    };
    let mut end = start;
    while end < bytes.len() && digits(&bytes[end]) {
        end += 1;
    }
    if end == start || bytes.get(end) != Some(&b';') {
        return None;
    }
    Some((&src[at + 1..end], end + 1))
}

/// A character that looks like Mermaid punctuation: its Unicode name and the
/// ASCII text it stands for, empty when no single replacement exists.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the text rules of the lint lanes call it")
)]
pub(crate) struct Lookalike {
    pub name: &'static str,
    pub ascii: &'static str,
}

#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the text rules of the lint lanes call it")
)]
pub(crate) fn lookalike(c: char) -> Option<Lookalike> {
    let (name, ascii) = match c {
        '\u{2010}' => ("hyphen", "-"),
        '\u{2011}' => ("non-breaking hyphen", "-"),
        '\u{2012}' => ("figure dash", "-"),
        '\u{2013}' => ("en dash", "--"),
        '\u{2014}' => ("em dash", "--"),
        '\u{2015}' => ("horizontal bar", "--"),
        '\u{2212}' => ("minus sign", "-"),
        '\u{FE58}' => ("small em dash", "--"),
        '\u{FE63}' => ("small hyphen-minus", "-"),
        '\u{FF0D}' => ("fullwidth hyphen-minus", "-"),
        '\u{2192}' => ("rightwards arrow", "-->"),
        '\u{27F6}' => ("long rightwards arrow", "-->"),
        '\u{2794}' => ("heavy wide-headed rightwards arrow", "-->"),
        '\u{279C}' => ("heavy round-tipped rightwards arrow", "-->"),
        '\u{21D2}' => ("rightwards double arrow", "==>"),
        '\u{27F9}' => ("long rightwards double arrow", "==>"),
        '\u{2190}' => ("leftwards arrow", ""),
        '\u{2194}' => ("left right arrow", "<-->"),
        '\u{201C}' => ("left double quotation mark", "\""),
        '\u{201D}' => ("right double quotation mark", "\""),
        '\u{201E}' => ("double low-9 quotation mark", "\""),
        '\u{201F}' => ("double high-reversed-9 quotation mark", "\""),
        '\u{2033}' => ("double prime", "\""),
        '\u{FF02}' => ("fullwidth quotation mark", "\""),
        '\u{2018}' => ("left single quotation mark", "'"),
        '\u{2019}' => ("right single quotation mark", "'"),
        '\u{201A}' => ("single low-9 quotation mark", "'"),
        '\u{201B}' => ("single high-reversed-9 quotation mark", "'"),
        '\u{2032}' => ("prime", "'"),
        '\u{FF07}' => ("fullwidth apostrophe", "'"),
        '\u{FF1A}' => ("fullwidth colon", ":"),
        '\u{2236}' => ("ratio", ":"),
        '\u{FF1B}' => ("fullwidth semicolon", ";"),
        '\u{FF0C}' => ("fullwidth comma", ","),
        '\u{FF08}' => ("fullwidth left parenthesis", "("),
        '\u{FF09}' => ("fullwidth right parenthesis", ")"),
        '\u{FF3B}' => ("fullwidth left square bracket", "["),
        '\u{FF3D}' => ("fullwidth right square bracket", "]"),
        '\u{FF5B}' => ("fullwidth left curly bracket", "{"),
        '\u{FF5D}' => ("fullwidth right curly bracket", "}"),
        '\u{FF1C}' => ("fullwidth less-than sign", "<"),
        '\u{FF1E}' => ("fullwidth greater-than sign", ">"),
        '\u{FF5C}' => ("fullwidth vertical line", "|"),
        '\u{FF1D}' => ("fullwidth equals sign", "="),
        '\u{FF03}' => ("fullwidth number sign", "#"),
        '\u{FF05}' => ("fullwidth percent sign", "%"),
        _ => return None,
    };
    Some(Lookalike { name, ascii })
}

/// The name of a character that renders as nothing and has no use in
/// diagram syntax.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the text rules of the lint lanes call it")
)]
pub(crate) fn invisible(c: char) -> Option<&'static str> {
    Some(match c {
        '\u{200B}' => "zero width space",
        '\u{2060}' => "word joiner",
        '\u{FEFF}' => "zero width no-break space",
        '\u{180E}' => "Mongolian vowel separator",
        '\u{2061}' => "function application",
        '\u{2062}' => "invisible times",
        '\u{2063}' => "invisible separator",
        '\u{2064}' => "invisible plus",
        _ => return None,
    })
}

/// The name of a space character other than U+0020 and tab.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the text rules of the lint lanes call it")
)]
pub(crate) fn nonstandard_space(c: char) -> Option<&'static str> {
    Some(match c {
        '\u{00A0}' => "no-break space",
        '\u{1680}' => "Ogham space mark",
        '\u{2000}' => "en quad",
        '\u{2001}' => "em quad",
        '\u{2002}' => "en space",
        '\u{2003}' => "em space",
        '\u{2004}' => "three-per-em space",
        '\u{2005}' => "four-per-em space",
        '\u{2006}' => "six-per-em space",
        '\u{2007}' => "figure space",
        '\u{2008}' => "punctuation space",
        '\u{2009}' => "thin space",
        '\u{200A}' => "hair space",
        '\u{202F}' => "narrow no-break space",
        '\u{205F}' => "medium mathematical space",
        '\u{3000}' => "ideographic space",
        _ => return None,
    })
}

#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the text rules of the lint lanes call it")
)]
pub(crate) fn safe_fix(title: &str, edits: Vec<Edit>) -> Fix {
    Fix {
        title: title.to_owned(),
        safety: FixSafety::Safe,
        edits,
    }
}

#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the text rules of the lint lanes call it")
)]
pub(crate) fn replace_edit(start: usize, end: usize, text: &str) -> Edit {
    Edit {
        span: Span { start, end },
        new_text: text.to_owned(),
    }
}
