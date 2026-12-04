fn row(code: &'static str) -> crate::r#gen::lintrules::LintRule {
    crate::r#gen::lintrules::LintRule {
        code,
        severity: "warning",
        summary: "rule message",
        help: "rule help",
        rationale: "",
        fix_safety: "none",
        aliases: &[],
        source: "own",
        status: "adopted",
        reason: "",
    }
}

#[test]
fn no_blocks_trigger_and_non_trigger() {
    let row = &row("block/no-blocks");
    for (source, expected) in [("block-beta\n", 1), ("block-beta\nA[\"alpha\"]\n", 0)] {
        let parsed = crate::syntax::block::parse(source, &[]);
        let (model, _) = crate::model::block::resolve(source, &parsed.document);
        let got = super::no_blocks(&model, row);
        assert_eq!(got.len(), expected, "{source}");
        for diagnostic in got {
            assert_eq!(diagnostic.code, row.code);
            assert_eq!(diagnostic.message, row.summary);
            assert_eq!(diagnostic.help, row.help);
            assert!(
                diagnostic.span.start <= diagnostic.span.end && diagnostic.span.end <= source.len()
            );
        }
    }
}

#[test]
fn columns_overflow_reports_lines_that_wrap() {
    let row = &row("block/columns-overflow");
    for (source, expected) in [
        ("block-beta\n  columns 2\n  a b c\n  d e\n", vec!["a b c"]),
        ("block-beta\n  columns 3\n  a:2 b c\n", vec!["a:2 b c"]),
        ("block-beta\n  columns 2\n  a space:2\n", vec!["a space:2"]),
        (
            "block-beta\n  columns 1\n  a block\n    columns 1\n    b c\n  end\n",
            vec!["a block", "b c"],
        ),
        ("block-beta\n  columns 2\n  a b\n  c a b\n", Vec::new()),
        ("block-beta\n  columns 1\n  a --> b\n", Vec::new()),
        ("block-beta\n  a b c d\n", Vec::new()),
    ] {
        let parsed = crate::syntax::block::parse(source, &[]);
        let (model, _) = crate::model::block::resolve(source, &parsed.document);
        let got: Vec<&str> = super::columns_overflow(source, &model, row)
            .iter()
            .map(|diagnostic| &source[diagnostic.span.start..diagnostic.span.end])
            .collect();
        assert_eq!(got, expected, "{source}");
    }
}

#[test]
fn undefined_class_reports_class_names_without_class_def() {
    for (source, expected) in [
        (
            "block-beta\n  a b\n  class a warn  \n  class b ok\n  classDef ok fill:#fff\n",
            vec!["warn"],
        ),
        (
            "block-beta\n  a\n  class a ok\n  classDef ok fill:#fff\n",
            Vec::new(),
        ),
    ] {
        let config = crate::LintConfig {
            select: vec!["block/undefined-class".to_owned()],
            ..Default::default()
        };
        let got: Vec<&str> = crate::lint(&crate::parse(source), &config)
            .iter()
            .map(|diagnostic| &source[diagnostic.span.start..diagnostic.span.end])
            .collect();
        assert_eq!(got, expected, "{source}");
    }
}
