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
