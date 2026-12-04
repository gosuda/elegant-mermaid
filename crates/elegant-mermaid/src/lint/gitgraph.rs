use crate::diag::{Diagnostic, Related};
use crate::r#gen::lintrules::LintRule;
use crate::model::gitgraph::Model;
use crate::source::Span;
use std::collections::BTreeMap;

pub(crate) fn duplicate_tag(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let mut seen = BTreeMap::new();
    let mut out = Vec::new();
    for (index, commit) in model.commit_history.iter().enumerate() {
        for tag in &commit.tags {
            if seen
                .insert(tag.as_str(), index)
                .is_some_and(|prior| prior != index)
            {
                out.push(super::common::row_diagnostic(
                    row,
                    row.summary.to_owned(),
                    commit.span,
                    Vec::new(),
                ));
            }
        }
    }
    out
}

pub(crate) fn no_commits(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    if model.commits.is_empty() {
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

pub(crate) fn checkout_before_branch(
    b: &super::common::Block<'_>,
    model: &Model,
    row: &LintRule,
) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for found in b.syntax.iter().filter(|d| {
        matches!(
            d.code,
            "gitgraph/unknown-branch" | "gitgraph/merge-unknown-branch"
        )
    }) {
        let Some(text) = b.source.get(found.span.start..found.span.end) else {
            continue;
        };
        let name = unquote_branch(text);
        let Some(branch) = model
            .branches
            .iter()
            .find(|branch| branch.name == name && branch.span.start > found.span.start)
        else {
            continue;
        };
        let related = Related {
            span: branch.span,
            message: "branch created here".to_owned(),
        };
        out.push(super::common::row_diagnostic(
            row,
            format!("branch {name} is used before its branch line"),
            found.span,
            vec![related],
        ));
    }
    out
}

fn unquote_branch(text: &str) -> &str {
    ['"', '\'']
        .iter()
        .find_map(|&quote| text.strip_prefix(quote)?.strip_suffix(quote))
        .unwrap_or(text)
}

#[cfg(test)]
#[path = "gitgraph_test.rs"]
mod tests;
