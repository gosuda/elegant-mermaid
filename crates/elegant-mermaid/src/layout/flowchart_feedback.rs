use std::collections::{BTreeMap, BTreeSet};

use crate::layout::input::Input;
use crate::layout::layered::LayoutError;
use crate::layout::layered::cycles::break_cycles;
use crate::layout::layered::graph::{Edge, Graph, Node, Params};
use crate::scene::{BoxRole, GroupRole, Item, Profile, Scene, ShapeStyle, metrics};

pub(super) fn improve(input: &Input, base: Scene, mut budget: bool) -> (Scene, bool) {
    if input.profile != Profile::Vector || input.options.thoroughness <= 1 {
        return (base, budget);
    }
    let mut best = base;
    let Ok(mut before) = metrics::measure(&best, 0) else {
        return (best, budget);
    };
    if !before.hard_ok || before.crossings == 0 {
        return (best, budget);
    }
    if let Ok(flipped) = feedback_ids(input)
        && !flipped.is_empty()
        && let Ok((mut trial, capped)) = super::flowchart_family(&reversed(input, &flipped))
    {
        budget = budget || capped;
        restore(&mut trial, &flipped);
        if let Ok(after) = metrics::measure(&trial, 0)
            && after.hard_ok
            && after.crossings < before.crossings
            && after.soft_cost <= before.soft_cost
        {
            best = trial;
            before = after;
        }
    }
    if before.hard_ok
        && before.crossings > 0
        && let Some(hub_trial) =
            crate::layout::flowchart_hub::trial_reciprocal_hub_ports(input, &best)
        && metrics::measure(&hub_trial, 0).is_ok_and(|after| {
            after.hard_ok
                && after.crossings < before.crossings
                && after.soft_cost <= before.soft_cost
        })
    {
        best = hub_trial;
    }
    (best, budget)
}

fn feedback_graph(input: &Input) -> Result<Graph, LayoutError> {
    let mut index = BTreeMap::new();
    let mut nodes = Vec::new();
    for b in input.boxes.iter().filter(|b| b.role == BoxRole::Node) {
        let decl = i32::try_from(nodes.len()).map_err(|_| LayoutError::Overflow)?;
        index.insert(b.id.as_str(), nodes.len());
        nodes.push(Node {
            decl,
            ..Node::default()
        });
    }
    let mut edges = Vec::new();
    for (position, r) in input.routes.iter().enumerate() {
        let (Some(&tail), Some(&head)) = (index.get(r.from.as_str()), index.get(r.to.as_str()))
        else {
            continue;
        };
        if tail != head {
            edges.push(Edge {
                tail,
                head,
                min_len: 1,
                decl: i32::try_from(position).map_err(|_| LayoutError::Overflow)?,
                reversed: false,
            });
        }
    }
    Ok(Graph {
        nodes,
        edges,
        params: Params::for_profile(input.profile.as_str())?,
    })
}

fn feedback_ids(input: &Input) -> Result<BTreeSet<&str>, LayoutError> {
    let graph = feedback_graph(input)?;
    let flags = break_cycles(&graph)?;
    let mut ids = BTreeSet::new();
    if !flags.contains(&true) {
        return Ok(ids);
    }
    let labelled: BTreeSet<_> = input.labels.iter().map(|l| l.owner.as_str()).collect();
    let bare: BTreeSet<_> = input
        .routes
        .iter()
        .filter(|r| !labelled.contains(r.id.as_str()))
        .map(|r| (r.from.as_str(), r.to.as_str()))
        .collect();
    for (edge, back) in graph.edges.iter().zip(flags) {
        if !back {
            continue;
        }
        let i = usize::try_from(edge.decl).map_err(|_| LayoutError::Domain)?;
        let r = &input.routes[i];
        if labelled.contains(r.id.as_str()) || !bare.contains(&(r.to.as_str(), r.from.as_str())) {
            ids.insert(r.id.as_str());
        }
    }
    Ok(ids)
}

fn reversed(input: &Input, ids: &BTreeSet<&str>) -> Input {
    let mut trial = input.clone();
    for r in &mut trial.routes {
        if ids.contains(r.id.as_str()) {
            std::mem::swap(&mut r.from, &mut r.to);
            std::mem::swap(&mut r.marker_start, &mut r.marker_end);
            std::mem::swap(&mut r.from_side, &mut r.to_side);
        }
    }
    trial
}

fn restore(scene: &mut Scene, ids: &BTreeSet<&str>) {
    for r in scene.routes_mut() {
        if ids.contains(r.id.as_str()) {
            std::mem::swap(&mut r.from, &mut r.to);
            std::mem::swap(&mut r.marker_start, &mut r.marker_end);
            r.points.reverse();
        }
    }
    for group in scene.items_mut() {
        if group.role == GroupRole::Edge && ids.contains(group.owner.as_str()) {
            restore_wire(&mut group.items);
        }
    }
}

fn restore_wire(items: &mut [Item]) {
    let mut first = None;
    for (index, item) in items.iter_mut().enumerate() {
        match item {
            Item::Polyline(line) if line.shape.style == ShapeStyle::Edge => line.points.reverse(),
            Item::MarkerRef(_) => {
                if let Some(start) = first {
                    items.swap(start, index);
                    break;
                }
                first = Some(index);
            }
            _ => {}
        }
    }
}
