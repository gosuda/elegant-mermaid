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
