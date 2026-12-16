use elegant_mermaid::{
    geom, layout, model,
    scene::{DumpOptions, GroupRole, Item, Profile, Scene, ShapeStyle, TextRole},
    syntax,
};

type TestResult = Result<(), Box<dyn std::error::Error>>;

const FORMULA: &str = r"$$\sqrt{longword}$$";

#[test]
fn swimlane_stack_moves_only_its_own_text_and_formula() -> TestResult {
    for direction in ["TB", "BT", "LR", "RL"] {
        let source = format!(
            "swimlane-beta {direction}\nsubgraph Alpha\n  A(Start here)\n  A2{{Check?}}\nend\nsubgraph Beta\n  B{{Answer?<br/>maybe}}\n  B --Yes--> C(Answer)\nend\nA --> A2\nA2 --> B\nB --> A\n"
        );
        let pre = syntax::preprocess::preprocess(&source);
        let parsed = syntax::swimlane::parse(&source, &pre.removed);
        let (resolved, diagnostics) = model::swimlane::resolve(&source, &parsed.document);
        assert!(
            pre.diagnostics.is_empty() && parsed.diagnostics.is_empty() && diagnostics.is_empty()
        );
        let mut input =
            layout::swimlane::from_swimlane(&resolved, Profile::Vector, DumpOptions::default());
        let owner = &input
            .routes
            .iter()
            .find(|r| r.from == "B" && r.to == "A")
            .ok_or("missing B to A")?
            .id;
        let label = |id: &str, text: &str| layout::input::Label {
            id: id.into(),
            owner: owner.clone(),
            role: TextRole::Label,
            text: text.into(),
        };
        for word in ["x", "aaaaaaaaaaaaaaaaaaaa"] {
            input.labels = vec![label("word", word), label("root", FORMULA)];
            check_stack(&layout::families::layout(&input)?.0, owner, word)?;
        }
    }
    Ok(())
}

fn check_stack(scene: &Scene, owner: &str, word: &str) -> TestResult {
    let [plain, formula] = scene.labels() else {
        return Err("lost a stacked label".into());
    };
    assert_eq!(
        (plain.id.as_str(), plain.owner.as_str(), plain.text.as_str()),
        ("word", owner, word)
    );
    assert_eq!(
        (
            formula.id.as_str(),
            formula.owner.as_str(),
            formula.text.as_str()
        ),
        ("root", owner, FORMULA)
    );
    assert!(!geom::intersects(plain.rect, formula.rect)?);
    let group = scene
        .items()
        .iter()
        .find(|g| g.role == GroupRole::Edge && g.owner == owner)
        .ok_or("missing edge group")?;
    let (mut letters, mut bar, mut sign) = (String::new(), false, false);
    for item in &group.items {
        match item {
            Item::Text(t) if t.role == TextRole::Label => {
                assert_eq!(t.rect, plain.rect, "the word must not follow the radical");
                letters.extend(t.lines.iter().flatten().map(|run| run.text.as_str()));
            }
            Item::Rect(r) if r.shape.style == ShapeStyle::Rule => {
                bar = true;
                assert!(
                    geom::contains(formula.rect, r.rect)?,
                    "the bar left the formula"
                );
            }
            Item::Polyline(p) if p.shape.style == ShapeStyle::Rule => {
                sign = true;
                assert_eq!(
                    p.points.first().ok_or("missing sign")?.x,
                    formula.rect.x,
                    "the radical left the formula"
                );
            }
            _ => {}
        }
    }
    assert_eq!(letters, word);
    assert!(bar && sign);
    Ok(())
}
