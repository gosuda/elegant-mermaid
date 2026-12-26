use super::ends::retarget;
use super::routing::{
    Channel, Grid, GridPoint, Obstacle, Reservation, Search, outward, reserve, simplify,
};
use super::{Axis, Input, lane_of, narrow};
use crate::geom::{Point, Rect, Size};
use crate::layout::direct_straighten::{
    count_ortho_bends, crossings_against_routes, in_route_scope, is_ortho_polyline, manhattan_len,
    points_bounded, polyline_cross_count, polyline_hits_rect_open,
};
use crate::scene::{BoxRole, Dump, Group, Profile, Scene, SceneBox, SceneRoute, metrics};

pub(super) struct BoundaryContext<'a> {
    pub(super) input: &'a Input,
    pub(super) canvas: Size,
    pub(super) axis: Axis,
    pub(super) slot: i64,
    pub(super) headings: &'a [Rect],
}

pub(super) fn shorten_boundaries(
    ctx: &BoundaryContext<'_>,
    dump: &mut Dump,
    items: &mut Vec<Group>,
) {
    if dump.options.profile != Profile::Vector || ctx.slot <= 0 {
        return;
    }
    let gutter = (ctx.slot / 3).max(1);
    let mean_extent = swimlane_mean_node_extent(&dump.boxes);
    let bend_weight = 2 * mean_extent;
    let cross_weight = 10 * bend_weight;

    let mut trial_dump = dump.clone();
    let mut trial_items = items.clone();
    let base_obstacles = collect_base_obstacles(&trial_dump, ctx.headings, ctx.axis, gutter);

    let weights = Weights {
        slot: ctx.slot,
        gutter,
        bend: bend_weight,
        cross: cross_weight,
    };
    let mut changed = false;
    for _ in 0..2 {
        for idx in 0..trial_dump.routes.len() {
            if reroute_one_boundary(
                ctx.input,
                ctx.axis,
                &weights,
                &base_obstacles,
                &mut trial_dump,
                &mut trial_items,
                idx,
            ) {
                changed = true;
            }
        }
    }
    if !changed {
        return;
    }
    let trial_scene = Scene::new(ctx.canvas, trial_dump, trial_items);
    let Ok(after_m) = metrics::measure(&trial_scene, 0) else {
        return;
    };
    if !after_m.hard_ok {
        return;
    }
    let (b_cross, b_bends, b_len) = swimlane_route_totals(&dump.routes);
    let (a_cross, a_bends, a_len) = swimlane_route_totals(trial_scene.routes());
    let b_score =
        b_cross * cross_weight + (i64::try_from(b_bends).unwrap_or(0)) * bend_weight + b_len;
    let a_score =
        a_cross * cross_weight + (i64::try_from(a_bends).unwrap_or(0)) * bend_weight + a_len;
    if a_cross <= b_cross && (a_cross < b_cross || a_score < b_score) {
        *dump = trial_scene.dump_part().clone();
        *items = trial_scene.items().to_vec();
    }
}

struct Weights {
    slot: i64,
    gutter: i64,
    bend: i64,
    cross: i64,
}

fn collect_base_obstacles(
    dump: &Dump,
    headings: &[Rect],
    axis: Axis,
    gutter: i64,
) -> Vec<Obstacle> {
    let mut out = Vec::new();
    for b in &dump.boxes {
        if b.exclusive {
            out.push(Obstacle::new(axis, b.rect));
        }
    }
    for &rect in headings {
        if rect.w > 0 && rect.h > 0 {
            out.push(Obstacle::new(axis, rect).padded(gutter));
        }
    }
    for l in &dump.labels {
        if l.rect.w > 0 && l.rect.h > 0 {
            out.push(Obstacle::new(axis, l.rect).padded(gutter));
        }
    }
    out
}

fn reroute_one_boundary(
    input: &Input,
    axis: Axis,
    weights: &Weights,
    base_obstacles: &[Obstacle],
    dump: &mut Dump,
    items: &mut [Group],
    idx: usize,
) -> bool {
    let Some(route) = dump.routes.get(idx) else {
        return false;
    };
    if !route.orthogonal || route.from == route.to || route.points.len() < 4 {
        return false;
    }
    let from_lane = lane_of(input, &route.from);
    let to_lane = lane_of(input, &route.to);
    if (from_lane.is_some() && from_lane == to_lane) || (from_lane.is_none() && to_lane.is_none()) {
        return false;
    }
    let cur_cross = crossings_against_routes(&dump.routes, idx, &route.points);
    let cur_bends = count_ortho_bends(&route.points);
    if cur_cross == 0 && cur_bends <= 2 {
        return false;
    }
    let (Some(fb), Some(tb)) = (
        dump.boxes
            .iter()
            .find(|b| b.id == route.from)
            .map(|b| b.rect),
        dump.boxes.iter().find(|b| b.id == route.to).map(|b| b.rect),
    ) else {
        return false;
    };
    let (Some(&p), Some(&q)) = (route.points.first(), route.points.last()) else {
        return false;
    };
    let Some(best_pts) =
        search_best_boundary_path(axis, weights, base_obstacles, dump, idx, (fb, tb), (p, q))
    else {
        return false;
    };
    let Some(r_mut) = dump.routes.get_mut(idx) else {
        return false;
    };
    retarget(items, &r_mut.id, &r_mut.points, &best_pts);
    r_mut.points = best_pts;
    true
}

fn search_best_boundary_path(
    axis: Axis,
    weights: &Weights,
    base_obstacles: &[Obstacle],
    dump: &Dump,
    idx: usize,
    boxes: (Rect, Rect),
    ends: (Point, Point),
) -> Option<Vec<Point>> {
    let route = dump.routes.get(idx)?;
    let (fb, tb) = boxes;
    let (p, q) = ends;
    let sp = axis.grid(p);
    let tp = axis.grid(q);
    let leave_dir = outward(axis, fb, sp.rank);
    let enter_dir = outward(axis, tb, tp.rank);
    let entry = GridPoint {
        cross: sp.cross,
        rank: sp.rank + leave_dir * weights.slot,
    };
    let exit = GridPoint {
        cross: tp.cross,
        rank: tp.rank + enter_dir * weights.slot,
    };
    let start_move = if leave_dir < 0 { 3 } else { 2 };
    let end_move = if enter_dir < 0 { 2 } else { 3 };
    let reserved = build_reservations(axis, &dump.routes, idx);

    let cur_cross = crossings_against_routes(&dump.routes, idx, &route.points);
    let cur_bends = i64::try_from(count_ortho_bends(&route.points)).unwrap_or(0);
    let cur_score =
        cur_cross * weights.cross + cur_bends * weights.bend + manhattan_len(&route.points);

    let mut best_pts: Option<Vec<Point>> = None;
    let mut best_cross = cur_cross;
    let mut best_score = cur_score;

    for inflate in [weights.gutter, 2 * weights.gutter, 0] {
        let grid = new_boundary_slot_grid(
            base_obstacles,
            &reserved,
            inflate,
            weights.slot,
            (entry, exit),
        );
        let search = Search::new(
            &grid,
            grid.vertex(exit),
            end_move,
            weights.bend,
            weights.cross,
        );
        let Ok(Some(vertices)) = search.run(grid.vertex(entry), start_move) else {
            continue;
        };
        if vertices.is_empty() {
            continue;
        }
        let Some(cand) = swimlane_grid_polyline(axis, &grid, &vertices, p, q) else {
            continue;
        };
        if !swimlane_cand_hard_clear(dump, idx, &cand, &grid, axis) {
            continue;
        }
        let c_cross = crossings_against_routes(&dump.routes, idx, &cand);
        let c_bends = i64::try_from(count_ortho_bends(&cand)).unwrap_or(0);
        let c_score = c_cross * weights.cross + c_bends * weights.bend + manhattan_len(&cand);
        if c_cross <= best_cross && c_score < best_score {
            best_pts = Some(cand);
            best_cross = c_cross;
            best_score = c_score;
        }
    }
    best_pts
}

fn build_reservations(axis: Axis, routes: &[SceneRoute], idx: usize) -> Vec<Reservation> {
    let Some(r) = routes.get(idx) else {
        return Vec::new();
    };
    let mut reserved = Vec::new();
    for (j, other) in routes.iter().enumerate() {
        if j == idx {
            continue;
        }
        let shared =
            r.from == other.from || r.from == other.to || r.to == other.from || r.to == other.to;
        for w in other.points.windows(2) {
            reserve(&mut reserved, axis.grid(w[0]), axis.grid(w[1]), shared);
        }
    }
    reserved
}

fn swimlane_mean_node_extent(boxes: &[SceneBox]) -> i64 {
    let mut nodes = 0i64;
    let mut sum = 0i64;
    for b in boxes {
        if b.role == BoxRole::Node {
            nodes += 1;
            sum += (i64::from(b.rect.w) + i64::from(b.rect.h)) / 2;
        }
    }
    if nodes == 0 {
        1024
    } else {
        (sum / nodes).max(1)
    }
}

fn new_boundary_slot_grid<'a>(
    obstacles: &'a [Obstacle],
    reserved: &'a [Reservation],
    inflate: i64,
    slot: i64,
    ends: (GridPoint, GridPoint),
) -> Grid<'a> {
    let (entry, exit) = ends;
    let mut g = Grid::new(obstacles, reserved, Channel::Separate, inflate, ends);
    let (lo_r, hi_r) = (entry.rank.min(exit.rank), entry.rank.max(exit.rank));
    if hi_r - lo_r > 2 * slot {
        let step = slot.max((hi_r - lo_r) / 12);
        let mut v = lo_r + step;
        while v < hi_r {
            g.rank.push(v);
            v += step;
        }
    }
    let (lo_c, hi_c) = (entry.cross.min(exit.cross), entry.cross.max(exit.cross));
    if hi_c - lo_c > 2 * slot {
        let step = slot.max((hi_c - lo_c) / 12);
        let mut v = lo_c + step;
        while v < hi_c {
            g.cross.push(v);
            v += step;
        }
    }
    g.cross.sort();
    g.cross.dedup();
    g.rank.sort();
    g.rank.dedup();
    g
}

fn swimlane_grid_polyline(
    axis: Axis,
    grid: &Grid<'_>,
    vertices: &[usize],
    source: Point,
    target: Point,
) -> Option<Vec<Point>> {
    let mut raw = Vec::with_capacity(vertices.len() + 2);
    raw.push(source);
    for &v in vertices {
        let pt = grid.point(v);
        let cross = narrow(pt.cross).ok()?;
        let rank = narrow(pt.rank).ok()?;
        raw.push(axis.at(cross, rank));
    }
    raw.push(target);
    Some(simplify(raw))
}

fn swimlane_cand_hard_clear(
    dump: &Dump,
    idx: usize,
    pts: &[Point],
    grid: &Grid<'_>,
    axis: Axis,
) -> bool {
    if !is_ortho_polyline(pts) || !points_bounded(pts) {
        return false;
    }
    if !pts
        .windows(2)
        .all(|w| grid.free(axis.grid(w[0]), axis.grid(w[1])))
    {
        return false;
    }
    let Some(r) = dump.routes.get(idx) else {
        return false;
    };
    for b in &dump.boxes {
        if !b.exclusive
            || b.id == r.from
            || b.id == r.to
            || in_route_scope(&dump.boxes, &r.from, &r.to, &b.id)
        {
            continue;
        }
        if polyline_hits_rect_open(pts, b.rect) {
            return false;
        }
    }
    true
}

fn swimlane_route_totals(routes: &[SceneRoute]) -> (i64, usize, i64) {
    let mut crossings = 0i64;
    let mut bends = 0usize;
    let mut length = 0i64;
    for (i, r) in routes.iter().enumerate() {
        bends += count_ortho_bends(&r.points);
        length += manhattan_len(&r.points);
        for other in routes.get(..i).unwrap_or_default() {
            crossings += polyline_cross_count(&r.points, &other.points);
        }
    }
    (crossings, bends, length)
}
