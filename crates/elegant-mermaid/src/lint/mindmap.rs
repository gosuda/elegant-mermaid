use crate::diag::{Diagnostic, Related};
use crate::r#gen::lintrules::LintRule;
use crate::model::mindmap::Model;
use crate::source::Span;
use std::collections::BTreeSet;

use super::common::{Block, row_diagnostic};
use super::scan::{code_lines, error_start_in, replace_edit, safe_fix};

pub(crate) fn duplicate_sibling(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for node in &model.nodes {
        if !seen.insert((node.parent, node.label.as_str())) && node.parent.is_some() {
            out.push(super::common::row_diagnostic(
                row,
                row.summary.to_owned(),
                node.span,
                Vec::new(),
            ));
        }
    }
    out
}

pub(crate) fn no_nodes(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    if model.nodes.is_empty() {
        vec![super::common::row_diagnostic(
            row,
            row.summary.to_owned(),
            Span { start: 0, end: 0 },
            Vec::new(),
        )]
    } else {
        Vec::new()
    }
}

pub(crate) fn deep_nesting(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for node in &model.nodes {
        let mut depth = 1;
        let mut parent = node.parent;
        while let Some(ancestor) = parent.and_then(|index| model.nodes.get(index)) {
            depth += 1;
            parent = ancestor.parent;
            if depth > model.nodes.len() {
                break;
            }
        }
        if depth > 5 {
            out.push(super::common::row_diagnostic(
                row,
                row.summary.to_owned(),
                node.span,
                Vec::new(),
            ));
        }
    }
    out
}

pub(crate) fn inconsistent_indent(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for parent in &model.nodes {
        let Some((first, rest)) = parent.children.split_first() else {
            continue;
        };
        let Some(first) = model.nodes.get(*first) else {
            continue;
        };
        let uneven = rest
            .iter()
            .filter_map(|&child| model.nodes.get(child))
            .filter(|node| node.level != first.level);
        for node in uneven {
            let related = Related {
                span: first.span,
                message: "first sibling indented here".to_owned(),
            };
            out.push(row_diagnostic(
                row,
                row.summary.to_owned(),
                node.span,
                vec![related],
            ));
        }
    }
    out
}

const SHAPES: [(&str, &str); 8] = [
    ("-)", "(-"),
    ("(-", "-)"),
    ("))", "(("),
    (")", "("),
    ("((", "))"),
    ("{{", "}}"),
    ("(", ")"),
    ("[", "]"),
];

pub(crate) fn label_needs_quotes(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for (start, end) in code_lines(b) {
        let Some((from, to)) = bare_label(b.source, start, end) else {
            continue;
        };
        if error_start_in(b, from, end + 1).is_none() {
            continue;
        }
        let quoted = format!("\"{}\"", b.source.get(from..to).unwrap_or_default());
        let mut diagnostic = row_diagnostic(
            row,
            row.summary.to_owned(),
            Span {
                start: from,
                end: to,
            },
            Vec::new(),
        );
        diagnostic.fixes = vec![safe_fix(
            "Wrap the label in double quotes",
            vec![replace_edit(from, to, &quoted)],
        )];
        out.push(diagnostic);
    }
    out
}

/// The label between the opener and the closer of a node line whose bare
/// label holds brackets that end the shape early.
fn bare_label(source: &str, start: usize, end: usize) -> Option<(usize, usize)> {
    let line = source.get(start..end)?.trim_end_matches([' ', '\t']);
    if line.trim_start_matches([' ', '\t']).starts_with("::") {
        return None;
    }
    let at = line.find(['(', '[', ')', '{', '}'])?;
    let rest = line.get(at..)?;
    let (open, close) = SHAPES.iter().find(|(open, _)| rest.starts_with(open))?;
    let inner = rest.get(open.len()..)?.strip_suffix(close)?;
    let quotable = !inner.is_empty()
        && !inner.contains(['"', '`'])
        && inner.contains([')', ']', '(', '}'])
        && balanced(inner);
    let from = start + at + open.len();
    quotable.then_some((from, from + inner.len()))
}

fn balanced(text: &str) -> bool {
    let mut open = Vec::new();
    for c in text.bytes() {
        match c {
            b'(' | b'[' | b'{' => open.push(c),
            b')' | b']' | b'}' if open.pop() != Some(opener_of(c)) => return false,
            _ => {}
        }
    }
    open.is_empty()
}

fn opener_of(closer: u8) -> u8 {
    match closer {
        b')' => b'(',
        b']' => b'[',
        _ => b'{',
    }
}

#[cfg(test)]
#[path = "mindmap_test.rs"]
mod tests;
