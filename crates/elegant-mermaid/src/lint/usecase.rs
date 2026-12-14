use crate::diag::Diagnostic;
use crate::r#gen::lintrules::LintRule;
use crate::model::usecase::Model;

use super::common::row_diagnostic;

pub(crate) fn run(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    match row.code {
        "usecase/undefined-class" => model
            .class_refs
            .iter()
            .filter(|reference| {
                !model
                    .definitions
                    .iter()
                    .any(|(name, _)| *name == reference.name)
            })
            .map(|reference| {
                row_diagnostic(row, row.summary.to_owned(), reference.span, Vec::new())
            })
            .collect(),
        _ => Vec::new(),
    }
}

#[cfg(test)]
#[path = "usecase_tests.rs"]
mod tests;
