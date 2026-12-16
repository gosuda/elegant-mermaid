use elegant_mermaid::{
    LayoutOptions, layout, parse,
    scene::{GroupRole, Item, ShapeStyle},
};

#[test]
fn radical_overbar_joins_sign_and_covers_the_radicand() -> Result<(), Box<dyn std::error::Error>> {
    for radical in [r"\sqrt{x}", r"\sqrt[3]{ab}", r"\sqrt{x+y}"] {
        let source = format!("flowchart TB\nA -->|\"$${radical}$$\"| B\n");
        let scene = layout(&parse(&source), &LayoutOptions::default())?;
        let group = scene
            .items()
            .iter()
            .find(|group| group.role == GroupRole::Edge)
            .ok_or("missing relationship")?;
        let tip = group
            .items
            .iter()
            .find_map(|item| match item {
                Item::Polyline(sign) if sign.shape.style == ShapeStyle::Rule => sign.points.last(),
                _ => None,
            })
            .ok_or("missing radical sign")?;
        let bar = group
            .items
            .iter()
            .find_map(|item| match item {
                Item::Rect(rule) if rule.shape.style == ShapeStyle::Rule => Some(rule.rect),
                _ => None,
            })
            .ok_or("missing radical overbar")?;
        let label = scene.labels().first().ok_or("missing formula")?;
        assert_eq!((bar.x, bar.y), (tip.x, tip.y), "{source}");
        assert!(bar.w > 0 && bar.h > 0);
        assert_eq!(bar.x + bar.w, label.rect.x + label.rect.w, "{source}");
    }
    Ok(())
}
