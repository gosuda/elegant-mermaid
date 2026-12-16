use elegant_mermaid::{LayoutOptions, geom, layout, parse};

#[test]
fn isolated_frame_reserves_the_whole_formula_before_placing_children()
-> Result<(), Box<dyn std::error::Error>> {
    for (outer, inner) in [("TB", "LR"), ("LR", "TB"), ("RL", "BT"), ("BT", "RL")] {
        for formula in [r"$$\sqrt{longword}$$", r"$$\frac{\quad}{\quad}$$"] {
            let source = format!(
                "swimlane-beta {outer}\nsubgraph Outer\nsubgraph Inner[\"{formula}\"]\n direction {inner}\n A(Start)\n B(End)\nend\nend\n"
            );
            let scene = layout(&parse(&source), &LayoutOptions::default())?;
            let frame = scene
                .boxes()
                .iter()
                .find(|b| b.id == "Inner")
                .ok_or("missing frame")?;
            let title = scene
                .labels()
                .iter()
                .find(|l| l.owner == frame.id)
                .ok_or("missing heading")?;
            assert!(
                geom::contains(frame.rect, title.rect)?,
                "{inner}: {formula} left its frame"
            );
            for id in ["A", "B"] {
                let child = scene
                    .boxes()
                    .iter()
                    .find(|b| b.id == id)
                    .ok_or("missing child")?;
                assert!(geom::contains(frame.rect, child.rect)?);
                assert!(
                    !geom::intersects(child.rect, title.rect)?,
                    "{inner}: {id} overlaps {formula}"
                );
            }
        }
    }
    Ok(())
}
