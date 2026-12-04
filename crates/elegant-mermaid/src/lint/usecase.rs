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
mod tests {
    #[test]
    fn undefined_class() {
        for (source, expected) in [
            (
                "usecase-beta\nactor User:::warn\nsystemBoundary b[\"Shop\"]:::box\n  Pay\nend\nUser --> Refund[\"Refund\"]:::ok\nclass Pay late\nclassDef box stroke:#333\n",
                vec!["warn", "ok", "late"],
            ),
            (
                "usecase-beta\nactor User:::warn\nUser --> Pay\nclassDef warn stroke:#333\n",
                Vec::new(),
            ),
        ] {
            let config = crate::LintConfig {
                select: vec!["usecase/undefined-class".to_owned()],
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
