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
mod tests {
    #[test]
    fn undefined_class() {
        for (source, expected) in [
            (
                "agentflow-beta TB\n  a[\"Plan\"]:::warn --> b[\"Act\"]\n  class b late\n  classDef calm,cool fill:#eef\n",
                vec!["warn", "late"],
            ),
            (
                "agentflow-beta TB\n  a[\"Plan\"]:::cool --> b[\"Act\"]\n  class b default\n  classDef calm,cool fill:#eef\n  classDef default fill:#fff\n",
                Vec::new(),
            ),
        ] {
            let config = crate::LintConfig {
                select: vec!["agentflow/undefined-class".to_owned()],
                ..Default::default()
            };
            let got: Vec<&str> = crate::lint(&crate::parse(source), &config)
                .iter()
                .map(|diagnostic| &source[diagnostic.span.start..diagnostic.span.end])
                .collect();
            assert_eq!(got, expected, "{source}");
        }
    }
}
