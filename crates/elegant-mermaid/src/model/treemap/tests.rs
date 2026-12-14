use super::resolve;
use crate::syntax::preprocess::preprocess;

#[test]
fn labels_decode_entities() {
    let source = "treemap-beta\ntitle T #quot;itle #35;\naccTitle: A #35;cc\nclassDef mycls fill:#333;\n\"A #35;sec\"\n  \"B #quot;eaf #9829;\": 1:::mycls\n";
    let removed = preprocess(source).removed;
    let (document, parsed) = crate::syntax::treemap::parse(source, &removed);
    assert!(parsed.is_empty(), "{parsed:?}");
    let (model, diagnostics) = resolve(source, &document);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(model.title, "T \"itle #");
    assert_eq!(model.acc_title, "A #35;cc");
    assert_eq!(model.roots.len(), 1);
    let root = &model.nodes[model.roots[0]];
    assert_eq!(root.name, "A #sec");
    assert_eq!(root.children.len(), 1);
    let child = &model.nodes[root.children[0]];
    assert_eq!(child.name, "B \"eaf \u{2665}");
    assert_eq!(child.selector, "mycls");
    assert_eq!(model.classes.len(), 1);
    assert_eq!(model.classes[0].name, "mycls");
    assert_eq!(model.classes[0].styles, vec!["fill:#333".to_owned()]);
}
