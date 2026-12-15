use super::*;

#[test]
fn treeview_semantics_keep_annotations_and_directory_suffix() {
    let source = "treeView-beta\n a// :::highlight icon() ## note\n    child\n b\n";
    let parsed = crate::syntax::treeview::parse(source, &[]);
    assert!(parsed.diagnostics.is_empty());
    let (model, diagnostics) = resolve(source, &parsed.document);
    assert!(diagnostics.is_empty());
    let node = &model.nodes[1];
    assert_eq!(
        (
            node.name.as_str(),
            node.directory,
            node.icon.as_str(),
            node.class.as_str(),
            node.description.as_str()
        ),
        ("a/", true, "none", "highlight", "note")
    );
    assert_eq!(model.nodes[2].parent, Some(1));
    assert_eq!(model.nodes[3].parent, Some(0));
}

#[test]
fn treeview_nesting_limit_counts_parent_chain_not_spaces() {
    let mut source = String::from("treeView-beta\n");
    for depth in 1..=65 {
        source.push_str(&" ".repeat(depth));
        source.push_str("node\n");
    }
    let parsed = crate::syntax::treeview::parse(&source, &[]);
    let (_, diagnostics) = resolve(&source, &parsed.document);
    assert_eq!(diagnostics.len(), 1);
    assert_eq!(diagnostics[0].code, "limit/nesting-depth");
    let source =
        "treeView-beta\n a\n                                                                b\n";
    let parsed = crate::syntax::treeview::parse(source, &[]);
    let (_, diagnostics) = resolve(source, &parsed.document);
    assert!(diagnostics.is_empty());
}

#[test]
fn treeview_init_config_overrides_frontmatter() {
    let source = "---\nconfig:\n  treeView:\n    rowIndent: 2\n---\n%%{init: {\"treeView\": {\"rowIndent\": 7.5}}}%%\ntreeView-beta\n a\n";
    let pre = preprocess(source);
    let parsed = crate::syntax::treeview::parse(source, &pre.removed);
    let (model, diagnostics) = resolve(source, &parsed.document);
    assert!(diagnostics.is_empty());
    assert_eq!(model.config.row_indent, Some(7500));
}

#[test]
fn labels_decode_entities_after_the_directory_marker() {
    let source = "treeView-beta\n title T#35;T\n accTitle: AT\n root#35;x/\n a#47;b\n child#quot;y :::hl icon(p:q) ## d#9829;z\n";
    let parsed = crate::syntax::treeview::parse(source, &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let (model, diagnostics) = resolve(source, &parsed.document);
    assert!(diagnostics.is_empty());
    assert_eq!(
        (model.title.as_str(), model.acc_title.as_str()),
        ("T#T", "AT")
    );
    assert_eq!(
        (model.nodes[1].name.as_str(), model.nodes[1].directory),
        ("root#x", true)
    );
    assert_eq!(
        (model.nodes[2].name.as_str(), model.nodes[2].directory),
        ("a/b", false)
    );
    let child = &model.nodes[3];
    assert_eq!(
        (
            child.name.as_str(),
            child.class.as_str(),
            child.icon.as_str(),
            child.description.as_str()
        ),
        ("child\"y", "hl", "p:q", "d\u{2665}z")
    );
}
