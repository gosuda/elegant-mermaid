use super::common::{Block, row_diagnostic};
use super::scan;
use super::sequence::{quoted, trim_end};
use super::suppression::skip_blanks;
use crate::diag::{Diagnostic, Edit};
use crate::r#gen::lintrules::LintRule;
use crate::model::class::Model;
use crate::source::Span;
use std::collections::BTreeSet;

const LEFT_HEADS: [&str; 5] = ["<|", "()", "<", "*", "o"];
const RIGHT_HEADS: [&str; 5] = ["|>", "()", ">", "*", "o"];
const SPACED_LEFT: [&str; 4] = ["<|", "()", "<", "*"];
const SPACED_RIGHT: [&str; 4] = ["|>", "()", ">", "*"];

pub(crate) fn run(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    match row.code {
        "class/duplicate-class" => {
            let mut seen = vec![false; model.classes.len()];
            for declaration in &model.declarations {
                if seen[declaration.class] {
                    out.push(super::common::row_diagnostic(
                        row,
                        row.summary.to_owned(),
                        declaration.span,
                        Vec::new(),
                    ));
                }
                seen[declaration.class] = true;
            }
        }
        "class/no-duplicate-methods" => {
            for class in &model.classes {
                let mut seen = BTreeSet::new();
                for member in &class.method_candidates {
                    if !seen.insert(member.key.as_str()) {
                        out.push(super::common::row_diagnostic(
                            row,
                            row.summary.to_owned(),
                            member.span,
                            Vec::new(),
                        ));
                    }
                }
            }
            out.sort_by_key(|diagnostic| diagnostic.span.start);
        }
        "class/undefined-class" => out = undefined_class(model, row),
        _ => {}
    }
    out
}

fn undefined_class(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let defined: BTreeSet<&str> = model
        .definitions
        .iter()
        .map(|(name, _)| name.as_str())
        .chain(["default"])
        .collect();
    model
        .css_references
        .iter()
        .filter(|reference| {
            !defined.contains(reference.name.as_str()) && reference.span.end > reference.span.start
        })
        .map(|reference| row_diagnostic(row, row.summary.to_owned(), reference.span, Vec::new()))
        .collect()
}

fn head_before(src: &[u8], from: usize, at: usize, heads: &[&'static str]) -> &'static str {
    heads
        .iter()
        .copied()
        .find(|head| at >= from + head.len() && &src[at - head.len()..at] == head.as_bytes())
        .unwrap_or("")
}

fn head_after(src: &[u8], at: usize, limit: usize, heads: &[&'static str]) -> &'static str {
    heads
        .iter()
        .copied()
        .find(|head| src[at..limit].starts_with(head.as_bytes()))
        .unwrap_or("")
}

fn bounded(src: &[u8], line: (usize, usize), start: usize, end: usize) -> bool {
    let edge = |c: u8| matches!(c, b' ' | b'\t' | b'"');
    (start == line.0 || edge(src[start - 1])) && (end == line.1 || edge(src[end]))
}

pub(crate) fn relation_arrow_typo(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let clean = scan::error_start_in(b, 0, b.source.len() + 1).is_none();
    let src = b.source.as_bytes();
    scan::code_lines(b)
        .into_iter()
        .filter_map(|line| {
            let limit = src[line.0..line.1]
                .iter()
                .position(|&c| c == b':')
                .map_or(line.1, |colon| line.0 + colon);
            single_line(b, row, line, limit).or_else(|| spaced_arrow(b, row, line, limit, clean))
        })
        .collect()
}

fn single_line(
    b: &Block<'_>,
    row: &LintRule,
    line: (usize, usize),
    limit: usize,
) -> Option<Diagnostic> {
    let src = b.source.as_bytes();
    for i in line.0..limit {
        let c = src[i];
        if !matches!(c, b'-' | b'.')
            || (i > line.0 && src[i - 1] == c)
            || (i + 1 < line.1 && src[i + 1] == c)
            || quoted(src, line.0, i)
        {
            continue;
        }
        let left = head_before(src, line.0, i, &LEFT_HEADS);
        let right = head_after(src, i + 1, limit, &RIGHT_HEADS);
        let (start, end) = (i - left.len(), i + 1 + right.len());
        if (left.is_empty() && right.is_empty())
            || !bounded(src, line, start, end)
            || scan::error_start_in(b, i, line.1 + 1).is_none()
        {
            continue;
        }
        let doubled = if c == b'-' { "--" } else { ".." };
        let mut found =
            row_diagnostic(row, row.summary.to_owned(), Span { start, end }, Vec::new());
        found.fixes.push(scan::safe_fix(
            &format!(
                "Replace {} with {left}{doubled}{right}",
                &b.source[start..end]
            ),
            vec![scan::replace_edit(i, i + 1, doubled)],
        ));
        return Some(found);
    }
    None
}

fn spaced_arrow(
    b: &Block<'_>,
    row: &LintRule,
    line: (usize, usize),
    limit: usize,
    clean: bool,
) -> Option<Diagnostic> {
    let src = b.source.as_bytes();
    for i in line.0..limit.saturating_sub(1) {
        let c = src[i];
        if !matches!(c, b'-' | b'.')
            || src[i + 1] != c
            || (i > line.0 && src[i - 1] == c)
            || (i + 2 < line.1 && src[i + 2] == c)
            || quoted(src, line.0, i)
        {
            continue;
        }
        let left_end = trim_end(src, line.0, i);
        let right_start = skip_blanks(src, i + 2, limit);
        let left = head_before(src, line.0, left_end, &SPACED_LEFT);
        let right = head_after(src, right_start, limit, &SPACED_RIGHT);
        let mut gaps = Vec::new();
        let (mut start, mut end) = (i, i + 2);
        if !left.is_empty() {
            start = left_end - left.len();
            push_gap(&mut gaps, left_end, i);
        }
        if !right.is_empty() {
            end = right_start + right.len();
            push_gap(&mut gaps, i + 2, right_start);
        }
        if gaps.is_empty() || !bounded(src, line, start, end) {
            continue;
        }
        let mut found =
            row_diagnostic(row, row.summary.to_owned(), Span { start, end }, Vec::new());
        if clean {
            found.fixes.push(scan::safe_fix(
                &format!(
                    "Replace {} with {left}{}{right}",
                    &b.source[start..end],
                    &b.source[i..i + 2]
                ),
                gaps,
            ));
        }
        return Some(found);
    }
    None
}

fn push_gap(gaps: &mut Vec<Edit>, start: usize, end: usize) {
    if start < end {
        gaps.push(scan::replace_edit(start, end, ""));
    }
}

fn angle_generic_at(src: &[u8], line: (usize, usize)) -> Option<(usize, usize)> {
    let at = skip_blanks(src, line.0, line.1);
    if !src[at..line.1].starts_with(b"class") {
        return None;
    }
    let name = skip_blanks(src, at + "class".len(), line.1);
    let mut lt = name;
    while lt < line.1 && !b" \t<{[:~\"".contains(&src[lt]) {
        lt += 1;
    }
    if name == at + "class".len() || lt == name || lt == line.1 || src[lt] != b'<' {
        return None;
    }
    let gt = src[lt + 1..line.1].iter().position(|&c| c == b'>')?;
    if gt == 0
        || src[lt + 1..lt + 1 + gt]
            .iter()
            .any(|c| b"<~\"{".contains(c))
    {
        return None;
    }
    Some((lt, lt + 1 + gt))
}

pub(crate) fn angle_generics(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let mut out = Vec::new();
    for line in scan::code_lines(b) {
        let Some((lt, gt)) = angle_generic_at(src, line) else {
            continue;
        };
        if scan::error_start_in(b, lt, line.1 + 1).is_none() {
            continue;
        }
        let inner = &b.source[lt + 1..gt];
        let span = Span {
            start: lt,
            end: gt + 1,
        };
        let mut found = row_diagnostic(row, row.summary.to_owned(), span, Vec::new());
        found.fixes.push(scan::safe_fix(
            &format!("Replace <{inner}> with ~{inner}~"),
            vec![
                scan::replace_edit(lt, lt + 1, "~"),
                scan::replace_edit(gt, gt + 1, "~"),
            ],
        ));
        out.push(found);
    }
    out
}

#[cfg(test)]
#[path = "class_tests.rs"]
mod tests;
