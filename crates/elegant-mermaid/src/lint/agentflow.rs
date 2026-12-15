use std::collections::BTreeSet;

use crate::diag::Diagnostic;
use crate::r#gen::lintrules::LintRule;
use crate::model::agentflow::Model;

use super::common::row_diagnostic;

pub(crate) fn run(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    match row.code {
        "agentflow/undefined-class" => {
            let defined: BTreeSet<&str> = model
                .class_defs
                .iter()
                .flat_map(|definition| definition.id.split(','))
                .collect();
            model
                .class_refs
                .iter()
                .filter(|reference| !defined.contains(reference.name.as_str()))
                .map(|reference| {
                    row_diagnostic(row, row.summary.to_owned(), reference.span, Vec::new())
                })
                .collect()
        }
        _ => Vec::new(),
    }
}

#[cfg(test)]
#[path = "agentflow_tests.rs"]
mod tests;
