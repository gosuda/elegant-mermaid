use elegant_mermaid::{LayoutOptions, layout, parse};

#[test]
fn reciprocal_links_take_two_clear_lanes_instead_of_one_hidden_return()
-> Result<(), Box<dyn std::error::Error>> {
    for direction in ["LR", "RL", "TB", "BT"] {
        let source = format!("flowchart {direction}\nA --> B\nB --> A\n");
        let scene = layout(&parse(&source), &LayoutOptions::default())?;
        let [forward, back] = scene.routes() else {
            return Err("a connection was dropped".into());
        };
        for r in [forward, back] {
            let start = r.points.first().ok_or("missing start")?;
            let end = r.points.last().ok_or("missing end")?;
            assert_ne!(start, end);
            assert!(
                r.points.iter().all(|p| p.x == start.x) || r.points.iter().all(|p| p.y == start.y),
                "unnecessary detour on {}: {:?}",
                r.id,
                r.points
            );
        }
        let a = forward.points.first().ok_or("missing forward port")?;
        let b = back.points.last().ok_or("missing return port")?;
        let source = scene
            .boxes()
            .iter()
            .find(|node| node.id == forward.from)
            .ok_or("missing source")?
            .rect;
        let (low, high, center) = if matches!(direction, "TB" | "BT") {
            (a.x, b.x, source.x + source.w / 2)
        } else {
            (a.y, b.y, source.y + source.h / 2)
        };
        let sign = if matches!(direction, "TB" | "LR") {
            1
        } else {
            -1
        };
        assert_eq!(center - low, sign * 4 * 64, "forward port at {direction}");
        assert_eq!(high - center, sign * 4 * 64, "return port at {direction}");
    }
    Ok(())
}
