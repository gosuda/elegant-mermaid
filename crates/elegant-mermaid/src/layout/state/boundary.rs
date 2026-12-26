use std::collections::{BTreeMap, BTreeSet};

use crate::geom::{COORD_LIMIT, Point, Rect, Size};
use crate::layout::direct_straighten::{
    box_cross_span, box_rank_span, in_route_scope, inflate_rect64, is_ortho_polyline, is_rank_x,
    make_rank_cross_point, on_box_boundary, points_bounded, polyline_hits_rect_open,
    retarget_edge_items, simplify_ortho,
};
use crate::layout::input::Input;
use crate::layout::layered::pipeline::LabelSpans;
use crate::scene::{BoxRole, Group, Item, PathCommand, Profile, Scene, SceneLabel, metrics};

const SLOT: i64 = 768;
const GAP: i64 = 256;

fn has_repeated_transition_captions(input: &Input) -> bool {
    let route_ids: BTreeSet<&str> = input.routes.iter().map(|r| r.id.as_str()).collect();
    let mut seen: BTreeMap<&str, usize> = BTreeMap::new();
    for l in &input.labels {
        if l.text.is_empty() || !route_ids.contains(l.owner.as_str()) {
            continue;
        }
        let count = seen.entry(l.text.as_str()).or_insert(0);
        *count += 1;
        if *count >= 2 {
            return true;
        }
    }
    false
}

struct ReturnLane {
    route_idx: usize,
    old_lane: i64,
    ct: i64,
    source_cross: i64,
    span_len: i64,
    label_width: i64,
}

pub(super) fn refine_group_boundaries(input: &Input, scene: &mut Scene, spans: &LabelSpans) {
    if input.profile != Profile::Vector
        || scene.dump_part().options.thoroughness <= 1
        || !has_repeated_transition_captions(input)
    {
        return;
    }
    let Ok(before_m) = metrics::measure(scene, 0) else {
        return;
    };
    if !before_m.hard_ok || before_m.crossings == 0 {
        return;
    }
    let rank_is_x = is_rank_x(scene.dump_part().options.direction);
    let Some(max_box_cross) = max_group_cross(scene, rank_is_x) else {
        return;
    };
    let mut lanes = collect_return_lanes(scene, rank_is_x, max_box_cross);
    if lanes.is_empty() {
        return;
    }
    let base_lane = lanes.iter().map(|l| l.old_lane).min().unwrap_or(0);
    lanes.sort_by(|a, b| {
        a.span_len
            .cmp(&b.span_len)
            .then_with(|| b.source_cross.cmp(&a.source_cross))
            .then_with(|| a.route_idx.cmp(&b.route_idx))
    });

    let mut trial = scene.clone();
    if !apply_return_lanes(&mut trial, spans, &lanes, base_lane, rank_is_x) {
        return;
    }
    if !grow_trial_canvas(&mut trial) {
        return;
    }
    if let Ok(after_m) = metrics::measure(&trial, 0)
        && after_m.hard_ok
        && after_m.crossings < before_m.crossings
        && after_m.soft_cost <= before_m.soft_cost
        && routes_clear_of_captions(&trial)
    {
        *scene = trial;
    }
}

fn routes_clear_of_captions(scene: &Scene) -> bool {
    for label in scene.labels() {
        if label.rect.w <= 0 || label.rect.h <= 0 {
            continue;
        }
        if scene
            .routes()
            .iter()
            .any(|route| polyline_hits_rect_open(&route.points, label.rect))
        {
            return false;
        }
    }
    true
}

fn max_group_cross(scene: &Scene, rank_is_x: bool) -> Option<i64> {
    let mut max_cross = 0i64;
    let mut has_group = false;
    for b in scene.boxes() {
        if b.role == BoxRole::Group {
            has_group = true;
        }
        let (_, hi) = box_cross_span(b.rect, rank_is_x);
        max_cross = max_cross.max(hi);
    }
    has_group.then_some(max_cross)
}

fn collect_return_lanes(scene: &Scene, rank_is_x: bool, max_box_cross: i64) -> Vec<ReturnLane> {
    let mut lanes = Vec::new();
    for (idx, r) in scene.routes().iter().enumerate() {
        if !r.orthogonal || r.from == r.to || r.points.len() < 5 {
            continue;
        }
        let pts = simplify_ortho(&r.points);
        if pts.len() < 5 {
            continue;
        }
        let Some((lane_cross, ct)) = outer_lane_segment(&pts, rank_is_x, max_box_cross) else {
            continue;
        };
        let (Some(fb), Some(tb)) = (
            scene.boxes().iter().find(|b| b.id == r.from),
            scene.boxes().iter().find(|b| b.id == r.to),
        ) else {
            continue;
        };
        let (f_lo, f_hi) = box_rank_span(fb.rect, rank_is_x);
        let (t_lo, t_hi) = box_rank_span(tb.rect, rank_is_x);
        let span_len = f_hi.max(t_hi) - f_lo.min(t_lo);
        let src_cross = if rank_is_x {
            i64::from(pts[0].y)
        } else {
            i64::from(pts[0].x)
        };
        let lw = scene
            .labels()
            .iter()
            .filter(|l| l.owner == r.id)
            .map(|l| {
                let (c_lo, c_hi) = box_cross_span(l.rect, rank_is_x);
                c_hi - c_lo
            })
            .max()
            .unwrap_or(0);
        lanes.push(ReturnLane {
            route_idx: idx,
            old_lane: lane_cross,
            ct,
            source_cross: src_cross,
            span_len,
            label_width: lw,
        });
    }
    lanes
}

fn outer_lane_segment(pts: &[Point], rank_is_x: bool, max_box_cross: i64) -> Option<(i64, i64)> {
    let mut lane_cross = -1i64;
    let mut ct = 0i64;
    for w in pts.windows(2) {
        let (a, b) = (w[0], w[1]);
        let seg = if rank_is_x && a.y == b.y && a.x != b.x {
            Some((i64::from(a.y), i64::from(b.x)))
        } else if !rank_is_x && a.x == b.x && a.y != b.y {
            Some((i64::from(a.x), i64::from(b.y)))
        } else {
            None
        };
        if let Some((seg_cross, r1)) = seg
            && seg_cross > max_box_cross
            && seg_cross > lane_cross
        {
            lane_cross = seg_cross;
            ct = r1;
        }
    }
    (lane_cross > max_box_cross).then_some((lane_cross, ct))
}

fn apply_return_lanes(
    trial: &mut Scene,
    spans: &LabelSpans,
    lanes: &[ReturnLane],
    base_lane: i64,
    rank_is_x: bool,
) -> bool {
    let mut offset = 0i64;
    for entry in lanes {
        let new_lane = base_lane + offset;
        offset += 2 * SLOT + entry.label_width;
        let delta = new_lane - entry.old_lane;
        let Some((route_id, route_to, prev_pts)) = trial
            .routes()
            .get(entry.route_idx)
            .map(|r| (r.id.clone(), r.to.clone(), r.points.clone()))
        else {
            continue;
        };
        if delta != 0 && !shift_route_labels(trial, spans, &route_id, delta, rank_is_x) {
            return false;
        }
        let Ok(new_lane_i32) = i32::try_from(new_lane) else {
            return false;
        };
        let pts = simplify_ortho(&prev_pts);
        let shifted: Vec<Point> = pts
            .into_iter()
            .map(|mut p| {
                if rank_is_x && i64::from(p.y) == entry.old_lane {
                    p.y = new_lane_i32;
                } else if !rank_is_x && i64::from(p.x) == entry.old_lane {
                    p.x = new_lane_i32;
                }
                p
            })
            .collect();
        let mut best_pts = simplify_ortho(&shifted);

        if let Some(g_rect) = trial
            .boxes()
            .iter()
            .find(|b| b.id == route_to && b.role == BoxRole::Group)
            .map(|b| b.rect)
        {
            let target_ctx = GroupTarget {
                idx: entry.route_idx,
                g_rect,
                lane_cross: new_lane,
                ct: entry.ct,
                rank_is_x,
            };
            if let Some(cand) = state_facing_group_target(trial, &best_pts, &target_ctx) {
                best_pts = cand;
            }
        }
        if let Some(r_mut) = trial.routes_mut().get_mut(entry.route_idx) {
            r_mut.points.clone_from(&best_pts);
        }
        retarget_edge_items(trial.items_mut(), &route_id, &prev_pts, &best_pts);
    }
    true
}

fn shift_route_labels(
    trial: &mut Scene,
    spans: &LabelSpans,
    route_id: &str,
    delta: i64,
    rank_is_x: bool,
) -> bool {
    let mut moves: Vec<(SceneLabel, Rect)> = Vec::new();
    for label in trial.labels_mut() {
        if label.owner != route_id {
            continue;
        }
        let before = label.rect;
        let mut after = before;
        if rank_is_x {
            let next_y = i64::from(after.y) + delta;
            if next_y.abs() > COORD_LIMIT
                || (next_y + i64::from(after.h)).abs() > COORD_LIMIT
                || i32::try_from(next_y).is_err()
            {
                return false;
            }
            after.y = i32::try_from(next_y).unwrap_or(after.y);
        } else {
            let next_x = i64::from(after.x) + delta;
            if next_x.abs() > COORD_LIMIT
                || (next_x + i64::from(after.w)).abs() > COORD_LIMIT
                || i32::try_from(next_x).is_err()
            {
                return false;
            }
            after.x = i32::try_from(next_x).unwrap_or(after.x);
        }
        label.rect = after;
        moves.push((label.clone(), before));
    }
    for (label, before) in moves {
        if !shift_caption_items(trial.items_mut(), spans, &label, before, delta, rank_is_x) {
            return false;
        }
    }
    true
}

fn shift_caption_items(
    groups: &mut [Group],
    spans: &LabelSpans,
    label: &SceneLabel,
    before: Rect,
    delta: i64,
    rank_is_x: bool,
) -> bool {
    let Some(group) = groups.iter_mut().find(|g| g.owner == label.owner) else {
        return true;
    };
    let Some(span) = spans.edges.get(&label.id) else {
        for item in &mut group.items {
            if let Item::Text(text) = item
                && text.rect == before
            {
                text.rect = label.rect;
                break;
            }
        }
        return true;
    };
    let start = group
        .items
        .partition_point(|item| !matches!(item, Item::Text(_)));
    let texts = span.texts.clone().map(|i| start + i);
    for index in span.shapes.clone().chain(texts) {
        let Some(item) = group.items.get_mut(index) else {
            continue;
        };
        if !shift_item_cross(item, delta, rank_is_x) {
            return false;
        }
    }
    true
}

fn shift_i32(val: &mut i32, delta: i64) -> bool {
    let Ok(next) = i32::try_from(i64::from(*val) + delta) else {
        return false;
    };
    *val = next;
    true
}

fn shift_point_cross(pt: &mut Point, delta: i64, rank_is_x: bool) -> bool {
    if rank_is_x {
        shift_i32(&mut pt.y, delta)
    } else {
        shift_i32(&mut pt.x, delta)
    }
}

fn shift_item_cross(item: &mut Item, delta: i64, rank_is_x: bool) -> bool {
    match item {
        Item::Rect(s) => {
            if rank_is_x {
                shift_i32(&mut s.rect.y, delta)
            } else {
                shift_i32(&mut s.rect.x, delta)
            }
        }
        Item::RoundRect(s) => {
            if rank_is_x {
                shift_i32(&mut s.rect.y, delta)
            } else {
                shift_i32(&mut s.rect.x, delta)
            }
        }
        Item::Text(s) => {
            if rank_is_x {
                shift_i32(&mut s.rect.y, delta)
            } else {
                shift_i32(&mut s.rect.x, delta)
            }
        }
        Item::Ellipse(s) => {
            if rank_is_x {
                shift_i32(&mut s.cy, delta)
            } else {
                shift_i32(&mut s.cx, delta)
            }
        }
        Item::Polygon(s) => s
            .points
            .iter_mut()
            .all(|p| shift_point_cross(p, delta, rank_is_x)),
        Item::Polyline(s) => s
            .points
            .iter_mut()
            .all(|p| shift_point_cross(p, delta, rank_is_x)),
        Item::Path(s) => s.commands.iter_mut().all(|cmd| match cmd {
            PathCommand::Move(p) | PathCommand::Line(p) => shift_point_cross(p, delta, rank_is_x),
            PathCommand::Curve { c1, c2, to } => {
                shift_point_cross(c1, delta, rank_is_x)
                    && shift_point_cross(c2, delta, rank_is_x)
                    && shift_point_cross(to, delta, rank_is_x)
            }
            PathCommand::Arc { centre, .. } => shift_point_cross(centre, delta, rank_is_x),
            PathCommand::Close => true,
        }),
        Item::MarkerRef(s) => shift_point_cross(&mut s.at, delta, rank_is_x),
        Item::SymbolRef(s) => shift_point_cross(&mut s.at, delta, rank_is_x),
    }
}

fn grow_trial_canvas(trial: &mut Scene) -> bool {
    let mut max_x = i64::from(trial.canvas().w);
    let mut max_y = i64::from(trial.canvas().h);
    for l in trial.labels() {
        max_x = max_x.max(i64::from(l.rect.x) + i64::from(l.rect.w) + SLOT);
        max_y = max_y.max(i64::from(l.rect.y) + i64::from(l.rect.h) + SLOT);
    }
    for r in trial.routes() {
        for p in &r.points {
            max_x = max_x.max(i64::from(p.x) + SLOT);
            max_y = max_y.max(i64::from(p.y) + SLOT);
        }
    }
    if max_x > COORD_LIMIT || max_y > COORD_LIMIT {
        return false;
    }
    let (Ok(w), Ok(h)) = (i32::try_from(max_x), i32::try_from(max_y)) else {
        return false;
    };
    trial.set_canvas(Size { w, h });
    true
}

struct GroupTarget {
    idx: usize,
    g_rect: Rect,
    lane_cross: i64,
    ct: i64,
    rank_is_x: bool,
}

fn state_facing_group_target(
    scene: &Scene,
    shifted: &[Point],
    t: &GroupTarget,
) -> Option<Vec<Point>> {
    let &[p0, p1, ..] = shifted else {
        return None;
    };
    if shifted.len() < 4 {
        return None;
    }
    let (g_cross_lo, g_cross_hi) = box_cross_span(t.g_rect, t.rank_is_x);
    let (g_rank_lo, g_rank_hi) = box_rank_span(t.g_rect, t.rank_is_x);
    let cs = if t.rank_is_x {
        i64::from(p1.x)
    } else {
        i64::from(p1.y)
    };
    let lane_start = make_rank_cross_point(cs, t.lane_cross, t.rank_is_x)?;

    if g_rank_lo <= t.ct
        && t.ct <= g_rank_hi
        && let (Some(lane_end), Some(target_pt)) = (
            make_rank_cross_point(t.ct, t.lane_cross, t.rank_is_x),
            make_rank_cross_point(t.ct, g_cross_hi, t.rank_is_x),
        )
    {
        let cand = simplify_ortho(&[p0, p1, lane_start, lane_end, target_pt]);
        if state_return_cand_clear(scene, t.idx, &cand) {
            return Some(cand);
        }
    }

    let mut port_cross = (g_cross_lo + SLOT).max(g_cross_hi - SLOT);
    if port_cross > g_cross_hi {
        port_cross = (g_cross_lo + g_cross_hi) / 2;
    }
    for outside_rank in [g_rank_lo - SLOT, g_rank_lo - SLOT / 2, g_rank_hi + SLOT / 2] {
        let face_rank = if outside_rank > g_rank_hi {
            g_rank_hi
        } else {
            g_rank_lo
        };
        let (Some(p2), Some(p3), Some(p4)) = (
            make_rank_cross_point(outside_rank, t.lane_cross, t.rank_is_x),
            make_rank_cross_point(outside_rank, port_cross, t.rank_is_x),
            make_rank_cross_point(face_rank, port_cross, t.rank_is_x),
        ) else {
            continue;
        };
        let cand = simplify_ortho(&[p0, p1, lane_start, p2, p3, p4]);
        if state_return_cand_clear(scene, t.idx, &cand) {
            return Some(cand);
        }
    }
    None
}

fn state_return_cand_clear(scene: &Scene, idx: usize, pts: &[Point]) -> bool {
    if !is_ortho_polyline(pts) || !points_bounded(pts) {
        return false;
    }
    let (Some(&first), Some(&last), Some(route)) =
        (pts.first(), pts.last(), scene.routes().get(idx))
    else {
        return false;
    };
    let (Some(fb), Some(tb)) = (
        scene.boxes().iter().find(|b| b.id == route.from),
        scene.boxes().iter().find(|b| b.id == route.to),
    ) else {
        return false;
    };
    if !on_box_boundary(first, fb.rect) || !on_box_boundary(last, tb.rect) {
        return false;
    }
    for b in scene.boxes() {
        let in_scope = in_route_scope(scene.boxes(), &route.from, &route.to, &b.id);
        if (b.exclusive || b.role == BoxRole::Group)
            && !in_scope
            && polyline_hits_rect_open(pts, b.rect)
        {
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
