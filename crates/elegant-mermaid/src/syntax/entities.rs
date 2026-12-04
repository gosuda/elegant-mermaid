//! The label entity rule of `spec/preprocessing.md`: a Mermaid entity code `#name;` or
//! `#digits;` and an HTML character reference `&name;`, `&#digits;`, or `&#xhex;` become
//! their characters in one left-to-right pass, a decoded character is never read again,
//! and [`LITERAL_MARK`] keeps a decoded character from acting as label syntax.

/// Written before each decoded character that the styled-label reader could read as
/// syntax; the reader shows the character after it as text and drops the mark.
pub(crate) const LITERAL_MARK: char = '\u{FDD0}';

pub(crate) fn decode_entities(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut openers = Vec::new();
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
                for character in value.chars() {
                    if character == '<' {
                        openers.push(out.len());
                    } else if marks_syntax(character) {
                        out.push(LITERAL_MARK);
                    }
                    out.push(character);
                }
                rest = tail.get(size..).unwrap_or("");
            }
            None => {
                out.push_str(tail.get(..1).unwrap_or(""));
                rest = tail.get(1..).unwrap_or("");
            }
        }
    }
    out.push_str(rest);
    mark_break_tags(out, &openers)
}

fn marks_syntax(character: char) -> bool {
    matches!(character, '*' | '_' | '$' | '\\' | LITERAL_MARK)
}

fn mark_break_tags(text: String, openers: &[usize]) -> String {
    let breaks: Vec<usize> = openers
        .iter()
        .copied()
        .filter(|&at| text.get(at..).is_some_and(starts_break_tag))
        .collect();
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

fn starts_break_tag(text: &str) -> bool {
    ["<br>", "<br/>", "<br />"].iter().any(|tag| {
        text.get(..tag.len())
            .is_some_and(|head| head.eq_ignore_ascii_case(tag))
    })
}

/// Drops each [`LITERAL_MARK`] and keeps the character after it, for text
/// that is shown without the styled-label reader.
pub(crate) fn plain_text(text: &str) -> String {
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
