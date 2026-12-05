//! The label entity rule of `spec/preprocessing.md`: a Mermaid entity code `#name;` or
//! `#digits;` and an HTML character reference `&name;`, `&#digits;`, or `&#xhex;` become
//! their characters in one left-to-right pass, a decoded character is never read again,
//! and [`LITERAL_MARK`] keeps a decoded character from acting as label syntax.

use std::ops::Range;

/// Written before each character that the styled-label reader could read as syntax
/// although it came from decoding: a decoded syntax character, and the `<` of a break tag
/// that holds a decoded character. The reader shows the character after it as text and
/// drops the mark.
pub(crate) const LITERAL_MARK: char = '\u{FDD0}';

pub(crate) fn decode_entities(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut decoded = Vec::new();
    let mut rest = text;
    while let Some(at) = rest.find(['#', '&', LITERAL_MARK]) {
        let (plain, tail) = rest.split_at(at);
        out.push_str(plain);
        if let Some(after) = tail.strip_prefix(LITERAL_MARK) {
            out.push(LITERAL_MARK);
            out.push(LITERAL_MARK);
            rest = after;
            continue;
        }
        match reference(tail) {
            Some((size, value)) => {
                let start = out.len();
                for character in value.chars() {
                    if marks_syntax(character) {
                        out.push(LITERAL_MARK);
                    }
                    out.push(character);
                }
                decoded.push(start..out.len());
                rest = tail.get(size..).unwrap_or("");
            }
            None => {
                out.push_str(tail.get(..1).unwrap_or(""));
                rest = tail.get(1..).unwrap_or("");
            }
        }
    }
    out.push_str(rest);
    mark_break_tags(out, &decoded)
}

fn marks_syntax(character: char) -> bool {
    matches!(character, '*' | '_' | '$' | '\\' | LITERAL_MARK)
}

/// Marks the `<` of each break tag that overlaps a decoded span. Upstream parses tags
/// before it decodes, so an entity form never completes a break tag there.
fn mark_break_tags(text: String, decoded: &[Range<usize>]) -> String {
    let mut spans = decoded.iter().peekable();
    let mut breaks = Vec::new();
    for (at, _) in text.match_indices('<') {
        while spans.next_if(|span| span.end <= at).is_some() {}
        let Some(span) = spans.peek() else {
            break;
        };
        if text
            .get(at..)
            .and_then(break_tag_size)
            .is_some_and(|size| span.start < at + size)
        {
            breaks.push(at);
        }
    }
    if breaks.is_empty() {
        return text;
    }
    let mut out = String::with_capacity(text.len() + breaks.len() * LITERAL_MARK.len_utf8());
    let mut last = 0;
    for at in breaks {
        out.push_str(text.get(last..at).unwrap_or(""));
        out.push(LITERAL_MARK);
        last = at;
    }
    out.push_str(text.get(last..).unwrap_or(""));
    out
}

fn break_tag_size(text: &str) -> Option<usize> {
    ["<br>", "<br/>", "<br />"].iter().find_map(|tag| {
        text.get(..tag.len())
            .filter(|head| head.eq_ignore_ascii_case(tag))
            .map(|_| tag.len())
    })
}

/// Drops each literal mark, U+FDD0, and keeps the character after it, for text that is
/// shown without the styled-label reader.
pub fn plain_text(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut characters = text.chars();
    while let Some(character) = characters.next() {
        if character == LITERAL_MARK {
            out.extend(characters.next());
        } else {
            out.push(character);
        }
    }
    out
}

fn reference(tail: &str) -> Option<(usize, String)> {
    if tail.starts_with('#') {
        mermaid_code(tail)
    } else if tail.starts_with("&#") {
        numeric_reference(tail)
    } else {
        let (name, size) = terminated(tail, 1, u8::is_ascii_alphanumeric)?;
        named(name).map(|value| (size, value))
    }
}

fn mermaid_code(tail: &str) -> Option<(usize, String)> {
    let (name, size) = terminated(tail, 1, |byte| {
        byte.is_ascii_alphanumeric() || *byte == b'_'
    })?;
    let value = if name.bytes().all(|byte| byte.is_ascii_digit()) {
        scalar(name, 10)
    } else {
        named(name)
    }?;
    Some((size, value))
}

fn numeric_reference(tail: &str) -> Option<(usize, String)> {
    let (radix, start, accept): (u32, usize, fn(&u8) -> bool) =
        if matches!(tail.as_bytes().get(2), Some(b'x' | b'X')) {
            (16, 3, u8::is_ascii_hexdigit)
        } else {
            (10, 2, u8::is_ascii_digit)
        };
    let (digits, size) = terminated(tail, start, accept)?;
    scalar(digits, radix).map(|value| (size, value))
}

fn terminated(tail: &str, start: usize, accept: impl Fn(&u8) -> bool) -> Option<(&str, usize)> {
    let bytes = tail.as_bytes();
    let end = start
        + bytes
            .get(start..)?
            .iter()
            .take_while(|byte| accept(byte))
            .count();
    if end == start || bytes.get(end) != Some(&b';') {
        return None;
    }
    Some((tail.get(start..end)?, end + 1))
}

fn scalar(digits: &str, radix: u32) -> Option<String> {
    u32::from_str_radix(digits, radix)
        .ok()
        .and_then(char::from_u32)
        .filter(|character| *character != '\0')
        .map(String::from)
}

fn named(name: &str) -> Option<String> {
    let key = format!("&{name};");
    let table = crate::r#gen::entities::ENTITIES;
    let at = table
        .binary_search_by(|row| row.name.cmp(key.as_str()))
        .ok()?;
    Some(
        table
            .get(at)?
            .cps
            .iter()
            .copied()
            .filter_map(char::from_u32)
            .collect(),
    )
}

#[cfg(test)]
mod tests;
