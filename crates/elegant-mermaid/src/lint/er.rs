use super::common::{Block, row_diagnostic};
use super::scan;
use super::sequence::{quoted, trim_end};
use super::suppression::skip_blanks;
use crate::diag::Diagnostic;
use crate::r#gen::lintrules::LintRule;
use crate::model::er::Model;
use crate::source::Span;
use std::collections::BTreeSet;

const LEFT_CARDINALITIES: [&str; 4] = ["|o", "||", "}o", "}|"];
const RIGHT_CARDINALITIES: [&str; 4] = ["o|", "||", "o{", "|{"];
const LINES: [&str; 4] = ["--", "..", ".-", "-."];

fn cardinality_at(src: &[u8], at: usize, limit: usize, set: &[&str]) -> bool {
    set.iter()
        .any(|cardinality| src[at..limit].starts_with(cardinality.as_bytes()))
}

fn typo_at(src: &[u8], start: usize, limit: usize) -> Option<usize> {
    (start..(limit + 1).saturating_sub(5))
        .find(|&i| {
            matches!(src[i + 2], b'-' | b'.')
                && cardinality_at(src, i, limit, &LEFT_CARDINALITIES)
                && cardinality_at(src, i + 3, limit, &RIGHT_CARDINALITIES)
        })
        .map(|i| i + 2)
}

fn relationship_end(src: &[u8], start: usize, limit: usize) -> Option<usize> {
    (start..(limit + 1).saturating_sub(6))
        .find(|&i| {
            cardinality_at(src, i, limit, &LEFT_CARDINALITIES)
                && cardinality_at(src, i + 4, limit, &RIGHT_CARDINALITIES)
                && LINES
                    .iter()
                    .any(|line| src[i + 2..limit].starts_with(line.as_bytes()))
        })
        .map(|i| i + 6)
}

pub(crate) fn relationship_typo(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let mut out = Vec::new();
    for (start, end) in scan::code_lines(b) {
        let limit = src[start..end]
            .iter()
            .position(|&c| c == b':')
            .map_or(end, |colon| start + colon);
        let Some(at) = typo_at(src, start, limit) else {
            continue;
        };
        if quoted(src, start, at) || scan::error_start_in(b, at, end + 1).is_none() {
            continue;
        }
        let line = if src[at] == b'-' { "--" } else { ".." };
        let fixed = format!(
            "{}{line}{}",
            &b.source[at - 2..at],
            &b.source[at + 1..at + 3]
        );
        let span = Span {
            start: at - 2,
            end: at + 3,
        };
        let mut found = row_diagnostic(row, row.summary.to_owned(), span, Vec::new());
        found.fixes.push(scan::safe_fix(
            &format!("Replace {} with {fixed}", &b.source[span.start..span.end]),
            vec![scan::replace_edit(at, at + 1, line)],
        ));
        out.push(found);
    }
    out
}

fn target_end(src: &[u8], mut at: usize, end: usize) -> usize {
    if at < end && src[at] == b'"' {
        return src[at + 1..end]
            .iter()
            .position(|&c| c == b'"')
            .map_or(at, |closing| at + closing + 2);
    }
    while at < end && !matches!(src[at], b' ' | b'\t' | b':') {
        at += 1;
    }
    at
}

pub(crate) fn relationship_label_missing(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let mut out = Vec::new();
    for (start, end) in scan::code_lines(b) {
        let Some(operator) = relationship_end(src, start, end) else {
            continue;
        };
        let target = skip_blanks(src, operator, end);
        let target_end = target_end(src, target, end);
        let after = skip_blanks(src, target_end, end);
        if quoted(src, start, operator)
            || target_end == target
            || (after < end && (src[after] != b':' || skip_blanks(src, after + 1, end) < end))
            || scan::error_start_in(b, target_end, end + 1).is_none()
        {
            continue;
        }
        let first = skip_blanks(src, start, end);
        let span = Span {
            start: first,
            end: trim_end(src, first, end),
        };
        out.push(row_diagnostic(
            row,
            row.summary.to_owned(),
            span,
            Vec::new(),
        ));
    }
    out
}

fn attribute_key(word: &[u8]) -> bool {
    matches!(
        word.strip_suffix(b",").unwrap_or(word),
        b"PK" | b"FK" | b"UK"
    )
}

fn spaced_name(src: &[u8], first: usize, last: usize) -> Option<Span> {
    if src[first..last].contains(&b'`') {
        return None;
    }
    let mut words: Vec<(usize, usize)> = Vec::new();
    let mut at = first;
    while at < last {
        let mut end = at;
        while end < last && !matches!(src[end], b' ' | b'\t') {
            end += 1;
        }
        if src[at] == b'"' || attribute_key(&src[at..end]) {
            break;
        }
        words.push((at, end));
        at = skip_blanks(src, end, last);
    }
    if words.len() < 3 || words.len().is_multiple_of(2) {
        return None;
    }
    Some(Span {
        start: words[1].0,
        end: words[words.len() - 1].1,
    })
}

fn anchored_names(
    b: &Block<'_>,
    row: &LintRule,
    names: &[Span],
    block_end: usize,
    out: &mut Vec<Diagnostic>,
) {
    out.extend(
        names
            .iter()
            .filter(|name| scan::error_start_in(b, name.start, block_end + 1).is_some())
            .map(|&name| row_diagnostic(row, row.summary.to_owned(), name, Vec::new())),
    );
}

pub(crate) fn attribute_name_space(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let mut out = Vec::new();
    let mut names = Vec::new();
    let mut in_block = false;
    for (start, end) in scan::code_lines(b) {
        let first = skip_blanks(src, start, end);
        let last = trim_end(src, first, end);
        if !in_block {
            in_block = src[last - 1] == b'{';
            names.clear();
        } else if src[first] == b'}' {
            anchored_names(b, row, &names, end, &mut out);
            in_block = false;
        } else if let Some(name) = spaced_name(src, first, last) {
            names.push(name);
        }
    }
    if in_block {
        anchored_names(b, row, &names, src.len(), &mut out);
    }
    out
}

pub(crate) fn duplicate_attribute(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for declaration in &model.declarations {
        let mut names = BTreeSet::new();
        for attr in &model.entities[declaration.entity].attributes[declaration.attributes.clone()] {
            if !names.insert(attr.name.as_str()) {
                out.push(super::common::row_diagnostic(
                    row,
                    row.summary.to_owned(),
                    attr.name_span,
                    Vec::new(),
                ));
            }
        }
    }
    out
}

pub(crate) fn duplicate_entity(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let mut seen = vec![false; model.entities.len()];
    for declaration in &model.declarations {
        if seen[declaration.entity] {
            out.push(super::common::row_diagnostic(
                row,
                row.summary.to_owned(),
                declaration.name_span,
                Vec::new(),
            ));
        }
        seen[declaration.entity] = true;
    }
    out
}

pub(crate) fn standalone_entity(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let mut related = BTreeSet::new();
    for relationship in &model.relationships {
        related.insert(relationship.from.as_str());
        related.insert(relationship.to.as_str());
    }
    for declaration in &model.declarations {
        if !related.contains(model.entities[declaration.entity].id.as_str()) {
            out.push(super::common::row_diagnostic(
                row,
                row.summary.to_owned(),
                declaration.name_span,
                Vec::new(),
            ));
        }
    }
    out
}

#[cfg(test)]
#[path = "er_tests.rs"]
mod tests;
