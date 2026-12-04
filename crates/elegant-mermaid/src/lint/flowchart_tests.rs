use std::collections::BTreeMap;

use crate::diag::Severity;
use crate::lint::lint_document;
use crate::options::LintConfig;

const ORPHANS: &str = "flowchart LR\n  A[a] --> B\n  C[c]\n  subgraph S\n    D\n  end\n  E\n  E --> F\n  style G fill:#f00\n";

fn flagged<'a>(source: &'a str, code: &str, config: &LintConfig) -> Vec<&'a str> {
    let document = crate::parse(source);
    lint_document(&document, config)
        .into_iter()
        .filter(|d| d.code == code)
        .map(|d| &source[d.span.start..d.span.end])
        .collect()
}

#[test]
fn orphan_nodes_stay_silent_by_default() {
    assert!(flagged(ORPHANS, "flowchart/no-orphan-nodes", &LintConfig::default()).is_empty());
}

#[test]
fn orphan_nodes_name_each_declared_node_without_an_edge() {
    let config = LintConfig {
        severity: BTreeMap::from([("flowchart/no-orphan-nodes".to_owned(), Severity::Warning)]),
        ..LintConfig::default()
    };
    assert_eq!(
        flagged(ORPHANS, "flowchart/no-orphan-nodes", &config),
        ["C", "D"]
    );
}
