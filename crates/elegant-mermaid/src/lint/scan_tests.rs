use super::common::Block;
use super::scan::{
    code_lines, entity_decodes, error_start_in, html_entity, invisible, lookalike, mermaid_entity,
    nonstandard_space, removed_at, replace_edit, safe_fix,
};
use crate::diag::{Diagnostic, Edit, FixSafety, Severity};
use crate::source::Span;

fn line_texts(src: &str) -> Vec<String> {
    let document = crate::document::parse_bytes(src.as_bytes());
    let prep = crate::syntax::preprocess::preprocess(document.source());
    let block = Block {
        source: document.source(),
        host_offset: 0,
        header: Span { start: 0, end: 0 },
        kind: None,
        frontmatter: prep.frontmatter.as_ref().map(|front| front.body),
        removed: &prep.removed,
        syntax: document.diagnostics(),
    };
    code_lines(&block)
        .into_iter()
        .map(|(start, end)| block.source[start..end].to_owned())
        .collect()
}

fn diagnostic(severity: Severity, start: usize, end: usize) -> Diagnostic {
    Diagnostic {
        code: "flowchart/unexpected-token",
        severity,
        message: String::new(),
        span: Span { start, end },
        related: Vec::new(),
        help: String::new(),
        fixes: Vec::new(),
    }
}

#[test]
fn code_lines_skip_what_the_preprocessor_removes() {
    let src = "---\ntitle: a #x; b\n---\nflowchart LR\n  %% A #foo; comment\n\n  A --> B\r\n  %%{init: {\"theme\": \"dark\"}}%%\n  B --> C";
    assert_eq!(line_texts(src), ["flowchart LR", "  A --> B", "  B --> C"]);
}

#[test]
fn error_start_in_anchors_only_errors() {
    let syntax = [
        diagnostic(Severity::Warning, 3, 4),
        diagnostic(Severity::Error, 7, 9),
    ];
    let removed = [Span { start: 0, end: 2 }];
    let block = Block {
        source: "0123456789",
        host_offset: 0,
        header: Span { start: 0, end: 0 },
        kind: None,
        frontmatter: None,
        removed: &removed,
        syntax: &syntax,
    };
    assert_eq!(error_start_in(&block, 0, 7), None);
    assert_eq!(error_start_in(&block, 5, 8), Some(7));
    assert!(removed_at(&block, 1));
    assert!(!removed_at(&block, 2));
}

#[test]
fn mermaid_entity_follows_the_upstream_token() {
    for (src, want) in [
        ("#quot; x", Some(("quot", 6))),
        ("#9829;", Some(("9829", 6))),
        ("#x41;", Some(("x41", 5))),
        ("#a_b;", Some(("a_b", 5))),
        ("#quot x", None),
        ("#;", None),
        ("#a-b;", None),
        ("#quot", None),
    ] {
        assert_eq!(mermaid_entity(src, 0), want, "{src}");
    }
}

#[test]
fn entity_decodes_matches_the_renderer() {
    for (code, want) in [
        ("#quot;", true),
        ("#9829;", true),
        ("#35;", true),
        ("#infin;", true),
        ("&quot;", true),
        ("&#35;", true),
        ("&#x23;", true),
        ("#foo;", false),
        ("#x41;", false),
        ("#0;", false),
        ("#99999999;", false),
        ("#55296;", false),
        ("&foo;", false),
        ("&#0;", false),
        ("&#xD800;", false),
    ] {
        assert_eq!(entity_decodes(code), want, "{code}");
    }
}

#[test]
fn html_entity_forms() {
    for (src, want) in [
        ("&quot;", Some(("quot", 6))),
        ("&#35;", Some(("#35", 5))),
        ("&#x1F600;", Some(("#x1F600", 9))),
        ("&amp b", None),
        ("&#xZZ;", None),
        ("& b;", None),
    ] {
        assert_eq!(html_entity(src, 0), want, "{src}");
    }
}

#[test]
fn character_tables() {
    assert_eq!(lookalike('\u{2014}').map(|l| l.ascii), Some("--"));
    assert_eq!(lookalike('\u{2014}').map(|l| l.name), Some("em dash"));
    assert_eq!(lookalike('\u{2192}').map(|l| l.ascii), Some("-->"));
    assert_eq!(
        lookalike('\u{2190}').map(|l| l.ascii),
        Some(""),
        "a left arrow has no single reading"
    );
    assert_eq!(lookalike('\u{201C}').map(|l| l.ascii), Some("\""));
    assert_eq!(lookalike(' '), None);
    assert_eq!(invisible('\u{200B}'), Some("zero width space"));
    assert_eq!(
        invisible('\u{200D}'),
        None,
        "a zero width joiner builds emoji sequences"
    );
    assert_eq!(nonstandard_space('\u{00A0}'), Some("no-break space"));
    assert_eq!(nonstandard_space('\t'), None);
}

#[test]
fn safe_fix_builder() {
    let fix = safe_fix("Replace", vec![replace_edit(2, 5, "x")]);
    assert_eq!(fix.safety, FixSafety::Safe);
    assert_eq!(
        fix.edits,
        [Edit {
            span: Span { start: 2, end: 5 },
            new_text: String::from("x"),
        }]
    );
}
