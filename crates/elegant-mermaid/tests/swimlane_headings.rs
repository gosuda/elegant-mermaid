use elegant_mermaid::{LayoutOptions, geom, layout, parse};

#[test]
fn cross_lane_routes_clear_a_heading_even_without_a_text_glyph()
-> Result<(), Box<dyn std::error::Error>> {
    let input = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../corpus/swimlane/mermaid/swimlanes~pr-check~8-query-process-2.mmd"
    ));
    let declaration = "subgraph \"Head of Engineering\"";
    for title in [r"$$\frac{\quad}{\quad}$$", r"$$\sqrt{heading}$$"] {
        let named = input.replace(declaration, &format!("subgraph Team[\"{title}\"]"));
        let implicit = input.replace(declaration, &format!("subgraph \"{title}\""));
        let explicit = layout(&parse(&named), &LayoutOptions::default())?;
        let title_box = explicit
            .labels()
            .iter()
            .find(|l| l.owner == "Team")
            .ok_or("missing measured title")?
            .rect;
        let clear = geom::inflate(title_box, 4 * 64)?;
        let unnamed = layout(&parse(&implicit), &LayoutOptions::default())?;
        for scene in [unnamed, explicit] {
            let route = scene
                .routes()
                .iter()
                .find(|r| r.from == "B" && r.to == "E")
                .ok_or("missing escalation")?;
            assert!(route.points.len() >= 2);
            for pair in route.points.windows(2) {
                let (a, b) = (pair[0], pair[1]);
                assert!(
                    a.x.max(b.x) <= clear.x
                        || a.x.min(b.x) >= clear.x + clear.w
                        || a.y.max(b.y) <= clear.y
                        || a.y.min(b.y) >= clear.y + clear.h,
                    "connector crosses the full heading reservation: {title}, {pair:?} vs {clear:?}"
                );
            }
        }
    }
    Ok(())
}
