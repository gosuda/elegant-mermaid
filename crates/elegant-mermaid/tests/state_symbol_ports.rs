use elegant_mermaid::{LayoutOptions, Scene, geom::Point, layout, parse, scene::Item};

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

fn arrow_tip(item: &Item) -> Option<Point> {
    match item {
        Item::MarkerRef(marker) => Some(marker.at),
        _ => None,
    }
}

fn line_start(item: &Item) -> Option<Point> {
    match item {
        Item::Polyline(line) => line.points.first().copied(),
        _ => None,
    }
}

fn painted_port(scene: &Scene) -> TestResult<(Point, &[Item])> {
    let route = scene.routes().first().ok_or("missing state transition")?;
    let group = |owner: &str| {
        scene
            .items()
            .iter()
            .find(|group| group.owner == owner)
            .ok_or("missing paint group")
    };
    let edge = group(&route.id)?;
    assert!(
        edge.items.iter().any(|item| matches!(item, Item::Text(_))),
        "transition lost its label: {route:?}"
    );
    let (port, symbol) = match (route.from.as_str(), route.to.as_str()) {
        ("Ready", symbol) => (edge.items.iter().find_map(arrow_tip), symbol),
        (symbol, "Ready") => (edge.items.iter().find_map(line_start), symbol),
        _ => return Err("missing transition to or from Ready".into()),
    };
    Ok((
        port.ok_or("missing arrow tip or line start")?,
        &group(symbol)?.items,
    ))
}

#[test]
fn labeled_transitions_touch_the_painted_choice_vertices() -> TestResult {
    for direction in ["TB", "BT", "LR", "RL"] {
        for edge in ["Ready --> Decision : A", "Decision --> Ready : A"] {
            let source = format!(
                "stateDiagram-v2\ndirection {direction}\nstate Decision <<choice>>\n{edge}\n"
            );
            let scene = layout(&parse(&source), &LayoutOptions::default())?;
            let (port, items) = painted_port(&scene)?;
            let diamond = items
                .iter()
                .find_map(|item| match item {
                    Item::Polygon(shape) => Some(shape),
                    _ => None,
                })
                .ok_or("missing choice diamond")?;
            assert!(
                diamond.points.contains(&port),
                "{direction} {edge}: {port:?} misses diamond {:?}",
                diamond.points
            );
        }
    }
    Ok(())
}

#[test]
fn labeled_transitions_touch_the_outer_start_and_end_circles() -> TestResult {
    for direction in ["TB", "BT", "LR", "RL"] {
        for edge in ["[*] --> Ready : i", "Ready --> [*] : i"] {
            let source = format!("stateDiagram-v2\ndirection {direction}\n{edge}\n");
            let scene = layout(&parse(&source), &LayoutOptions::default())?;
            let (port, items) = painted_port(&scene)?;
            let outer = items
                .iter()
                .filter_map(|item| match item {
                    Item::Ellipse(shape) => Some(shape),
                    _ => None,
                })
                .max_by_key(|shape| shape.rx)
                .ok_or("missing state circle")?;
            let dx = i128::from(port.x) - i128::from(outer.cx);
            let dy = i128::from(port.y) - i128::from(outer.cy);
            let (rx, ry) = (i128::from(outer.rx), i128::from(outer.ry));
            assert_eq!(
                (dx * ry).pow(2) + (dy * rx).pow(2),
                (rx * ry).pow(2),
                "{direction} {edge}: {port:?} misses outer circle {outer:?}"
            );
        }
    }
    Ok(())
}
