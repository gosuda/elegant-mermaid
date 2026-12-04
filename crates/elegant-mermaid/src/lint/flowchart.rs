use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{Diagnostic, Related};
use crate::r#gen::lintrules::LintRule;
use crate::model::flowchart::{Decl, Model};
use crate::source::Span;

use super::common::{Block, row_diagnostic};
use super::flowchart_text as text;

/// Runs one flowchart rule: the text rules read the block, the others read
/// the resolved model.
pub(crate) fn run(
    block: &Block<'_>,
    model: Option<&crate::model::Resolved>,
    row: &LintRule,
) -> Vec<Diagnostic> {
    match row.code {
        "flowchart/prefer-flowchart" => text::prefer_flowchart(block, row),
        "flowchart/require-direction" => text::require_direction(block, row),
        _ => match model {
            Some(crate::model::Resolved::Flowchart(model)) => model_rule(block, model, row),
            _ => Vec::new(),
        },
    }
}

fn model_rule(block: &Block<'_>, model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let source = block.source;
    match row.code {
        "flowchart/duplicate-ids" => decls_against_first(model, row, |first, later| first != later),
        "flowchart/no-duplicate-node-declarations" => {
            decls_against_first(model, row, |first, later| first == later)
        }
        "flowchart/subgraph-id-collision" => spans(&model.subgraph_collisions, row),
        "flowchart/label-at-in-unquoted" => spans(&model.unquoted_at_spans, row),
        "flowchart/no-empty-labels" => spans(&model.empty_labels, row),
        "flowchart/no-duplicate-edges" => duplicate_edges(source, model, row),
        "flowchart/no-self-loop" => self_loops(source, model, row),
        "flowchart/no-orphan-nodes" => orphan_nodes(model, row),
        _ => Vec::new(),
    }
}

fn spans(list: &[Span], row: &LintRule) -> Vec<Diagnostic> {
    list.iter()
        .map(|span| row_diagnostic(row, row.summary.to_owned(), *span, Vec::new()))
        .collect()
}

fn related(row: &LintRule, span: Span, first: Span) -> Diagnostic {
    row_diagnostic(
        row,
        row.summary.to_owned(),
        span,
        vec![Related {
            span: first,
            message: "first declared here".to_owned(),
        }],
    )
}

fn decls_against_first(
    model: &Model,
    row: &LintRule,
    clash: fn(&str, &str) -> bool,
) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for node in &model.nodes {
        let mut first: Option<(&Decl, &str)> = None;
        for decl in &node.decls {
            let Some(label) = decl.label.as_deref() else {
                continue;
            };
            match first {
                None => first = Some((decl, label)),
                Some((known, known_label)) if clash(known_label, label) => {
                    out.push(related(row, decl.span, known.span));
                }
                Some(_) => {}
            }
        }
    }
    out
}

fn link_span(source: &str, span: Span) -> Span {
    let bytes = source.as_bytes();
    let mut start = span.start;
    while start < span.end && matches!(bytes[start], b' ' | b'\t') {
        start += 1;
    }
    let mut end = span.end;
    while end > start && matches!(bytes[end - 1], b' ' | b'\t') {
        end -= 1;
    }
    Span { start, end }
}

fn duplicate_edges(source: &str, model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let mut first: BTreeMap<(&str, &str, &str), Span> = BTreeMap::new();
    let mut out = Vec::new();
    for edge in &model.edges {
        let key = (
            edge.from.as_str(),
            edge.to.as_str(),
            edge.label.as_deref().unwrap_or_default(),
        );
        let span = link_span(source, edge.span);
        match first.get(&key) {
            Some(prior) => out.push(related(row, span, *prior)),
            None => {
                first.insert(key, span);
            }
        }
    }
    out
}

fn self_loops(source: &str, model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    model
        .edges
        .iter()
        .filter(|edge| edge.from == edge.to)
        .map(|edge| {
            row_diagnostic(
                row,
                row.summary.to_owned(),
                link_span(source, edge.span),
                Vec::new(),
            )
        })
        .collect()
}

fn group_ids(model: &Model) -> BTreeSet<&str> {
    model.groups.iter().map(|group| group.id.as_str()).collect()
}

fn orphan_nodes(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let groups = group_ids(model);
    let linked: BTreeSet<&str> = model
        .edges
        .iter()
        .flat_map(|edge| [edge.from.as_str(), edge.to.as_str()])
        .collect();
    model
        .nodes
        .iter()
        .filter(|node| !linked.contains(node.id.as_str()) && !groups.contains(node.id.as_str()))
        .filter_map(|node| node.decls.first())
        .map(|decl| row_diagnostic(row, row.summary.to_owned(), decl.span, Vec::new()))
        .collect()
}
