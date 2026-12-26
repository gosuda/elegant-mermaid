use crate::error::RenderError;
use crate::layout::families;
use crate::scene::{DumpOptions, Profile, Scene, metrics};
use crate::syntax::preprocess::preprocess;

fn layout_flowchart(
    src: &str,
    profile: Profile,
) -> Result<(Scene, metrics::Metrics), RenderError> {
    let pre = preprocess(src);
    let parsed = crate::syntax::flowchart::parse(src, &pre.removed);
    let (model, _) = crate::model::flowchart::resolve(src, &parsed.document);
    let input = crate::layout::flowchart::from_flowchart(&model, profile, DumpOptions::default());
    let (scene, _) = families::layout(&input)?;
    let m = metrics::measure(&scene, 0).map_err(|_| RenderError::Overflow)?;
    Ok((scene, m))
}

fn layout_state(src: &str) -> Result<(Scene, metrics::Metrics), RenderError> {
    let pre = preprocess(src);
    let parsed = crate::syntax::state::parse(src, &pre.removed);
    let (model, _) = crate::model::state::resolve(src, &parsed.document);
    let input = crate::layout::state::from_state(&model, Profile::Vector, DumpOptions::default())
        .map_err(|_| RenderError::Overflow)?;
    let (scene, _) = families::layout(&input)?;
    let m = metrics::measure(&scene, 0).map_err(|_| RenderError::Overflow)?;
    Ok((scene, m))
}

fn layout_swimlane(src: &str) -> Result<(Scene, metrics::Metrics), RenderError> {
    let pre = preprocess(src);
    let parsed = crate::syntax::swimlane::parse(src, &pre.removed);
    let (model, _) = crate::model::swimlane::resolve(src, &parsed.document);
    let input =
        crate::layout::swimlane::from_swimlane(&model, Profile::Vector, DumpOptions::default());
    let (scene, _) = families::layout(&input)?;
    let m = metrics::measure(&scene, 0).map_err(|_| RenderError::Overflow)?;
    Ok((scene, m))
}

#[test]
fn routing_quality_l1_reciprocal_hubs() -> Result<(), RenderError> {
    let matrix = include_str!(
        "../../../../corpus/flowchart/mermaid-rs-renderer/benches~fixtures~flowchart_port_alignment_matrix.mmd"
    );
    let (_, m_matrix) = layout_flowchart(matrix, Profile::Vector)?;
    assert!(m_matrix.hard_ok && m_matrix.crossings < 121 && m_matrix.soft_cost <= 1747);

    let hub = include_str!(
        "../../../../corpus/flowchart/mermaid-rs-renderer/docs~comparison_sources~flowchart_hub_spoke.mmd"
    );
    let (_, m_hub) = layout_flowchart(hub, Profile::Vector)?;
    assert!(m_hub.hard_ok && m_hub.crossings == 0 && m_hub.soft_cost <= 365);

    for dir in ["LR", "RL", "TB", "BT"] {
        let src = format!(
            "flowchart {dir}
  H[Hub] --> A[Alpha]
  A --> H
  H --> B[Beta]
  B --> H
  H --> C[Gamma]
  C --> H
"
        );
        let (_, m) = layout_flowchart(&src, Profile::Vector)?;
        assert!(m.hard_ok && m.crossings == 0);
    }
    Ok(())
}

#[test]
fn routing_quality_l2_state_repeated_captions() -> Result<(), RenderError> {
    let src = include_str!(
        "../../../../corpus/state/mermaid/state-diagram-v2~nightly-check~should-render-edge-labels-correctly.mmd"
    );
    let (s, m) = layout_state(src)?;
    assert!(m.hard_ok && m.crossings < 19 && m.soft_cost <= 1008);
    let t4_count = s
        .labels()
        .iter()
        .filter(|l| l.text.starts_with("Transition4"))
        .count();
    assert!(t4_count >= 2);
    Ok(())
}

#[test]
fn routing_quality_l3_swimlane_boundaries() -> Result<(), RenderError> {
    let pebr = include_str!(
        "../../../../corpus/swimlane/mermaid/swimlanes~pr-check~pebr-2-edge-intrudes-lane-label.mmd"
    );
    let (_, m_pebr) = layout_swimlane(pebr)?;
    assert!(m_pebr.hard_ok && m_pebr.crossings == 0 && m_pebr.soft_cost <= 399);

    let messy = include_str!(
        "../../../../corpus/swimlane/mermaid/swimlanes~pr-check~14-messy-layout.mmd"
    );
    let (_, m_messy) = layout_swimlane(messy)?;
    assert!(m_messy.hard_ok && m_messy.crossings == 0);
    Ok(())
}

#[test]
fn routing_quality_l4_mixed_return_lanes() -> Result<(), RenderError> {
    let mixed = "flowchart TB
  A --> B
  B --> C
  C --> D
  D -->|very long return transition caption here| A
  D -->|s1| B
  C -->|s2| A
  B --> A
";
    let uniform = "flowchart TB
  A --> B
  B --> C
  C --> D
  D -->|very long return transition caption here| A
  D -->|very long return transition caption here| B
  C -->|very long return transition caption here| A
  B -->|very long return transition caption here| A
";
    for prof in [Profile::Vector, Profile::Cell] {
        let (s_mix, m_mix) = layout_flowchart(mixed, prof)?;
        let (s_uni, m_uni) = layout_flowchart(uniform, prof)?;
        assert!(m_mix.hard_ok && m_uni.hard_ok && s_mix.canvas().w < s_uni.canvas().w);
    }
    Ok(())
}

#[test]
fn routing_quality_l5_parallel_jog_straightening() -> Result<(), RenderError> {
    let bundle = include_str!(
        "../../../../corpus/flowchart/mermaid-rs-renderer/benches~fixtures~flowchart_parallel_edges_bundle.mmd"
    );
    let (s_b, m_b) = layout_flowchart(bundle, Profile::Vector)?;
    assert!(
        m_b.hard_ok
            && m_b.crossings == 0
            && m_b.bends < 74
            && m_b.soft_cost < 284
            && s_b.routes().len() == 17
    );

    let stack = include_str!(
        "../../../../corpus/flowchart/mermaid-rs-renderer/benches~fixtures~flowchart_parallel_label_stack.mmd"
    );
    let (s_s, m_s) = layout_flowchart(stack, Profile::Vector)?;
    assert!(
        m_s.hard_ok
            && m_s.crossings == 0
            && m_s.bends < 62
            && m_s.soft_cost < 256
            && s_s.routes().len() == 12
    );
    Ok(())
}
