use elegant_mermaid::{LayoutOptions, layout, parse};

#[test]
fn reachable_fan_rails_run_straight_from_hub_to_label() -> Result<(), Box<dyn std::error::Error>> {
    let hub = "H[Very broad rectangular hub node with a long label]";
    for direction in ["TB", "BT"] {
        for edges in [
            format!(
                "{hub} --> D[Chain middle]\nD --> E[Chain end]\nH -->|a1| A[Alpha]\nH -->|b2| B[Beta]"
            ),
            format!(
                "C[Chain start] --> D[Chain middle]\nD --> {hub}\nA[Alpha] -->|a1| H\nB[Beta] -->|b2| H"
            ),
        ] {
            let source = format!("flowchart {direction}\n{edges}\n");
            let scene = layout(&parse(&source), &LayoutOptions::default())?;
            assert_eq!(scene.labels().len(), 2);
            for label in scene.labels() {
                let route = scene
                    .routes()
                    .iter()
                    .find(|r| r.id == label.owner)
                    .ok_or("missing relationship")?;
                assert!(route.points.len() >= 2);
                assert!(
                    route.points.iter().all(|p| p.x + 4 * 64 == label.rect.x),
                    "unnecessary jog beside {}: {:?}",
                    label.text,
                    route.points
                );
            }
        }
    }
    Ok(())
}
