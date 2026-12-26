use std::collections::{BTreeMap, BTreeSet};

use super::direct_straighten::{
    box_cross_span, box_rank_face, box_rank_span, in_route_scope, inflate_rect64,
    is_ortho_polyline, is_rank_x, make_rank_cross_point, on_box_boundary, points_bounded,
    polyline_hits_rect_open, retarget_edge_items, simplify_ortho,
};
use super::input::Input;
use crate::geom::{Point, Rect};
use crate::scene::{BoxRole, Scene, SceneBox};

const SLOT: i64 = 768;
const GAP: i64 = 256;

fn reciprocal_hubs(input: &Input, scene: &Scene) -> Vec<String> {
    let labelled: BTreeSet<&str> = scene.labels().iter().map(|l| l.owner.as_str()).collect();
    let mut degree: BTreeMap<&str, usize> = BTreeMap::new();
    let mut unlabelled_pairs: BTreeSet<(&str, &str)> = BTreeSet::new();
    for r in scene.routes() {
        if r.from == r.to {
            continue;
        }
        *degree.entry(r.from.as_str()).or_insert(0) += 1;
        *degree.entry(r.to.as_str()).or_insert(0) += 1;
        if !labelled.contains(r.id.as_str()) {
            unlabelled_pairs.insert((r.from.as_str(), r.to.as_str()));
        }
    }
    let mut has_reciprocal: BTreeSet<&str> = BTreeSet::new();
    for r in scene.routes() {
        if r.from != r.to
            && !labelled.contains(r.id.as_str())
            && unlabelled_pairs.contains(&(r.to.as_str(), r.from.as_str()))
        {
            has_reciprocal.insert(r.from.as_str());
            has_reciprocal.insert(r.to.as_str());
        }
    }
    let mut hubs: Vec<String> = input
        .boxes
        .iter()
        .filter(|b| {
            b.role == BoxRole::Node
                && b.exclusive
                && degree.get(b.id.as_str()).copied().unwrap_or(0) >= 4
                && has_reciprocal.contains(b.id.as_str())
        })
        .map(|b| b.id.clone())
        .collect();
    hubs.sort_by(|a, b| {
        let da = degree.get(a.as_str()).copied().unwrap_or(0);
        let db = degree.get(b.as_str()).copied().unwrap_or(0);
        db.cmp(&da)
    });
    hubs
}

struct Corridor<'a> {
    hub_id: &'a str,
    peer_id: &'a str,
    h_rank: i64,
    u_rank: i64,
    u_rect: Rect,
    rank_is_x: bool,
}

fn corridor_unblocked(boxes: &[SceneBox], c: &Corridor<'_>) -> bool {
    let (r_lo, r_hi) = (c.h_rank.min(c.u_rank), c.h_rank.max(c.u_rank));
    let (u_cross_lo, u_cross_hi) = box_cross_span(c.u_rect, c.rank_is_x);
    for b in boxes {
        if !b.exclusive || b.id == c.hub_id || b.id == c.peer_id {
            continue;
        }
        let (b_r_lo, b_r_hi) = box_rank_span(b.rect, c.rank_is_x);
        if b_r_hi <= r_lo || b_r_lo >= r_hi {
            continue;
        }
        let (b_c_lo, b_c_hi) = box_cross_span(b.rect, c.rank_is_x);
        if b_c_lo - GAP < u_cross_hi && u_cross_lo < b_c_hi + GAP {
            return false;
        }
    }
    true
}

fn hub_route_clear(scene: &Scene, idx: usize, pts: &[Point]) -> bool {
    if !is_ortho_polyline(pts) || !points_bounded(pts) {
        return false;
    }
    let (Some(&first), Some(&last), Some(route)) =
        (pts.first(), pts.last(), scene.routes().get(idx))
    else {
        return false;
    };
    let Some(fb) = scene.boxes().iter().find(|b| b.id == route.from) else {
        return false;
    };
    let Some(tb) = scene.boxes().iter().find(|b| b.id == route.to) else {
        return false;
    };
    if !on_box_boundary(first, fb.rect) || !on_box_boundary(last, tb.rect) {
        return false;
    }
    if (fb.exclusive && polyline_hits_rect_open(pts, fb.rect))
        || (tb.exclusive && polyline_hits_rect_open(pts, tb.rect))
    {
        return false;
    }
    for b in scene.boxes() {
        if !b.exclusive
            || b.id == route.from
            || b.id == route.to
            || in_route_scope(scene.boxes(), &route.from, &route.to, &b.id)
        {
            continue;
        }
        if polyline_hits_rect_open(pts, b.rect) {
            return false;
        }
    }
    for l in scene.labels() {
        if l.rect.w <= 0 || l.rect.h <= 0 {
            continue;
        }
        let Some(padded) = inflate_rect64(l.rect, GAP) else {
            return false;
        };
        if polyline_hits_rect_open(pts, padded) {
            return false;
        }
    }
    true
}

struct HubEdge {
    route_idx: usize,
    peer_id: String,
    peer_rect: Rect,
    peer_rank: i64,
    peer_center2: i64,
}

struct HubSideContext<'a> {
    input: &'a Input,
    labelled: &'a BTreeSet<String>,
    hub_id: &'a str,
    h_rect: Rect,
    dir: i64,
    rank_is_x: bool,
}

fn collect_eligible_hub_edges(
    ctx: &HubSideContext<'_>,
    trial: &Scene,
    claimed: &[bool],
) -> Vec<HubEdge> {
    let h_rank = box_rank_face(ctx.h_rect, ctx.rank_is_x, ctx.dir);
    let mut eligible = Vec::new();
    for (idx, r) in trial.routes().iter().enumerate() {
        if claimed.get(idx).copied().unwrap_or(true)
            || !r.orthogonal
            || r.from == r.to
            || ctx.labelled.contains(&r.id)
        {
            continue;
        }
        if ctx
            .input
            .routes
            .get(idx)
            .is_some_and(|ir| ir.from_side.is_some() || ir.to_side.is_some())
        {
            continue;
        }
        let peer_id = if r.from == ctx.hub_id {
            r.to.as_str()
        } else if r.to == ctx.hub_id {
            r.from.as_str()
        } else {
            continue;
        };
        let Some(peer_box) = trial
            .boxes()
            .iter()
            .find(|b| b.id == peer_id && b.role == BoxRole::Node && b.exclusive)
        else {
            continue;
        };
        let u_rect = peer_box.rect;
        let u_rank = box_rank_face(u_rect, ctx.rank_is_x, -ctx.dir);
        if ctx.dir * (u_rank - h_rank) < 2 * SLOT {
            continue;
        }
        let corr = Corridor {
            hub_id: ctx.hub_id,
            peer_id,
            h_rank,
            u_rank,
            u_rect,
            rank_is_x: ctx.rank_is_x,
        };
        if !corridor_unblocked(trial.boxes(), &corr) {
            continue;
        }
        let (u_lo, u_hi) = box_cross_span(u_rect, ctx.rank_is_x);
        eligible.push(HubEdge {
            route_idx: idx,
            peer_id: peer_id.to_owned(),
            peer_rect: u_rect,
            peer_rank: u_rank,
            peer_center2: u_lo + u_hi,
        });
    }
    eligible
}

fn assign_peer_ports(eligible: &[HubEdge], rank_is_x: bool) -> Vec<i64> {
    let mut by_peer: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (pos, e) in eligible.iter().enumerate() {
        by_peer.entry(e.peer_id.as_str()).or_default().push(pos);
    }
    let mut q_cross = vec![0i64; eligible.len()];
    for positions in by_peer.values_mut() {
        positions.sort_by_key(|&pos| {
            eligible
                .get(pos)
                .map_or(usize::MAX, |edge| edge.route_idx)
        });
        let Some(&first_pos) = positions.first() else {
            continue;
        };
        let Some(first_edge) = eligible.get(first_pos) else {
            continue;
        };
        let (u_lo, u_hi) = box_cross_span(first_edge.peer_rect, rank_is_x);
        let u_len = u_hi - u_lo;
        let ku = i64::try_from(positions.len()).unwrap_or(1);
        for (j, &pos) in positions.iter().enumerate() {
            let j64 = i64::try_from(j + 1).unwrap_or(1);
            if let Some(slot) = q_cross.get_mut(pos) {
                *slot = u_lo + (j64 * u_len) / (ku + 1);
            }
        }
    }
    q_cross
}

fn assign_channel_steps(p_cross: &[i64], q_cross: &[i64]) -> (Vec<i64>, i64) {
    let mut uppers = Vec::new();
    let mut lowers = Vec::new();
    for (pos, (&p, &q)) in p_cross.iter().zip(q_cross).enumerate() {
        if q < p {
            uppers.push(pos);
        } else if q > p {
            lowers.push(pos);
        }
    }
    let m = i64::try_from(uppers.len() + lowers.len()).unwrap_or(0);
    let mut chan_step = vec![0i64; p_cross.len()];
    let mut step = 0i64;
    for pos in uppers {
        if let Some(slot) = chan_step.get_mut(pos) {
            *slot = step;
            step += 1;
        }
    }
    for &pos in lowers.iter().rev() {
        if let Some(slot) = chan_step.get_mut(pos) {
            *slot = step;
            step += 1;
        }
    }
    (chan_step, m)
}

fn route_hub_side(ctx: &HubSideContext<'_>, trial: &mut Scene, claimed: &mut [bool]) -> bool {
    let mut eligible = collect_eligible_hub_edges(ctx, trial, claimed);
    if eligible.len() < 2 {
        return false;
    }
    eligible.sort_by(|a, b| {
        a.peer_center2
            .cmp(&b.peer_center2)
            .then_with(|| a.route_idx.cmp(&b.route_idx))
    });
    let (h_cross_lo, h_cross_hi) = box_cross_span(ctx.h_rect, ctx.rank_is_x);
    let h_cross_len = h_cross_hi - h_cross_lo;
    let k = i64::try_from(eligible.len()).unwrap_or(1);
    let p_cross: Vec<i64> = (0..eligible.len())
        .map(|pos| {
            let p64 = i64::try_from(pos + 1).unwrap_or(1);
            h_cross_lo + (p64 * h_cross_len) / (k + 1)
        })
        .collect();
    let q_cross = assign_peer_ports(&eligible, ctx.rank_is_x);

    let h_rank = box_rank_face(ctx.h_rect, ctx.rank_is_x, ctx.dir);
    let near_rank = eligible.iter().fold(eligible[0].peer_rank, |acc, e| {
        if ctx.dir > 0 {
            acc.min(e.peer_rank)
        } else {
            acc.max(e.peer_rank)
        }
    });
    let span = ((near_rank - h_rank).abs() - 2 * SLOT).max(0);
    let (chan_step, m) = assign_channel_steps(&p_cross, &q_cross);

    let mut changed = false;
    for (pos, e) in eligible.iter().enumerate() {
        let pc = p_cross.get(pos).copied().unwrap_or(h_cross_lo);
        let qc = q_cross.get(pos).copied().unwrap_or(pc);
        let step = chan_step.get(pos).copied().unwrap_or(0);
        let (Some(p0), Some(p3)) = (
            make_rank_cross_point(h_rank, pc, ctx.rank_is_x),
            make_rank_cross_point(e.peer_rank, qc, ctx.rank_is_x),
        ) else {
            continue;
        };
        let mut raw = if pc == qc {
            vec![p0, p3]
        } else {
            let dist = ((step + 1) * span) / (m + 1);
            let ch = h_rank + ctx.dir * (SLOT + dist);
            let (Some(p1), Some(p2)) = (
                make_rank_cross_point(ch, pc, ctx.rank_is_x),
                make_rank_cross_point(ch, qc, ctx.rank_is_x),
            ) else {
                continue;
            };
            vec![p0, p1, p2, p3]
        };
        if trial
            .routes()
            .get(e.route_idx)
            .is_some_and(|r| r.from != ctx.hub_id)
        {
            raw.reverse();
        }
        let cand = simplify_ortho(&raw);
        if hub_route_clear(trial, e.route_idx, &cand) {
            let Some((id, prev)) = trial
                .routes()
                .get(e.route_idx)
                .map(|r| (r.id.clone(), r.points.clone()))
            else {
                continue;
            };
            if let Some(r_mut) = trial.routes_mut().get_mut(e.route_idx) {
                r_mut.points.clone_from(&cand);
            }
            retarget_edge_items(trial.items_mut(), &id, &prev, &cand);
            if let Some(flag) = claimed.get_mut(e.route_idx) {
                *flag = true;
            }
            changed = true;
        }
    }
    changed
}

pub(super) fn trial_reciprocal_hub_ports(input: &Input, base: &Scene) -> Option<Scene> {
    let hubs = reciprocal_hubs(input, base);
    if hubs.is_empty() {
        return None;
    }
    let rank_is_x = is_rank_x(base.dump_part().options.direction);
    let labelled: BTreeSet<String> = base.labels().iter().map(|l| l.owner.clone()).collect();
    let mut trial = base.clone();
    let mut claimed = vec![false; trial.routes().len()];
    let mut changed_any = false;

    for hub_id in &hubs {
        let Some(h_rect) = trial
            .boxes()
            .iter()
            .find(|b| b.id == *hub_id)
            .map(|b| b.rect)
        else {
            continue;
        };
        for dir in [1i64, -1i64] {
            let ctx = HubSideContext {
                input,
                labelled: &labelled,
                hub_id,
                h_rect,
                dir,
                rank_is_x,
            };
            if route_hub_side(&ctx, &mut trial, &mut claimed) {
                changed_any = true;
            }
        }
    }
    changed_any.then_some(trial)
}
