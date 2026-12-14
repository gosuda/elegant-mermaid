use std::collections::BTreeSet;

use crate::diag::Diagnostic;
use crate::r#gen::lintrules::LintRule;
use crate::model::block::{Block as Node, Model};
use crate::source::Span;

use super::common::row_diagnostic;
use super::suppression::{line_at, skip_blanks};

pub(crate) fn no_blocks(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    if !model
        .root
        .children
        .iter()
        .any(|child| child.kind != "space")
    {
        vec![row_diagnostic(
            row,
            row.summary.to_owned(),
            Span { start: 0, end: 0 },
            Vec::new(),
        )]
    } else {
        Vec::new()
    }
}

pub(crate) fn undefined_class(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    model
        .class_refs
        .iter()
        .filter(|reference| !model.classes.iter().any(|class| class.id == reference.name))
        .map(|reference| row_diagnostic(row, row.summary.to_owned(), reference.span, Vec::new()))
        .collect()
}

struct Rows<'a> {
    src: &'a [u8],
    row: &'a LintRule,
    edge_lines: BTreeSet<usize>,
    out: Vec<Diagnostic>,
}

/// Reports each source line whose first declarations need more columns than
/// the `columns` value of their composite, skipping lines that hold edges.
pub(crate) fn columns_overflow(source: &str, model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let src = source.as_bytes();
    let mut rows = Rows {
        src,
        row,
        edge_lines: model
            .edges
            .iter()
            .map(|edge| line_start(src, edge.statement_span.start))
            .collect(),
        out: Vec::new(),
    };
    rows.composite(&model.root);
    rows.out
}

impl Rows<'_> {
    fn composite(&mut self, parent: &Node) {
        if parent.columns > 0 {
            self.overflows(parent);
        }
        for child in &parent.children {
            if child.kind == "composite" {
                self.composite(child);
            }
        }
    }

    fn overflows(&mut self, parent: &Node) {
        let mut widths: Vec<(usize, i64)> = Vec::new();
        for child in &parent.children {
            let line = line_start(self.src, child.id_span.start);
            match widths.iter_mut().find(|(start, _)| *start == line) {
                Some((_, width)) => *width += i64::from(child.span),
                None => widths.push((line, i64::from(child.span))),
            }
        }
        for (line, width) in widths {
            if self.edge_lines.contains(&line) || width <= i64::from(parent.columns) {
                continue;
            }
            let found = line_at(self.src, line);
            let start = skip_blanks(self.src, found.start, found.end);
            let mut end = found.end;
            while end > start && matches!(self.src[end - 1], b' ' | b'\t') {
                end -= 1;
            }
            let message = format!(
                "blocks on this line take {width} columns, but columns is {}",
                parent.columns
            );
            self.out.push(row_diagnostic(
                self.row,
                message,
                Span { start, end },
                Vec::new(),
            ));
        }
    }
}

fn line_start(src: &[u8], mut at: usize) -> usize {
    while at > 0 && !matches!(src[at - 1], b'\n' | b'\r') {
        at -= 1;
    }
    at
}

#[cfg(test)]
#[path = "block_tests.rs"]
mod tests;
