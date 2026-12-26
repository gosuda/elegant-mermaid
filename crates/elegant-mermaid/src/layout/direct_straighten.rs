use super::input::Input;
use super::layered::pipeline::marker_axis;
use crate::geom::{COORD_LIMIT, Point, Rect, polyline_hits_rect};
use crate::scene::{
    BoxRole, Direction, Group, GroupRole, Item, Profile, Scene, SceneBox, SceneLabel, SceneRoute,
    ShapeStyle,
};

pub(super) fn is_layered_kind(kind: &str) -> bool {
    matches!(
        kind,
        "flowchart"
            | "class"
            | "requirement"
            | "er"
            | "c4"
            | "usecase"
            | "agentflow"
            | "swimlane"
            | "state"
    )
}

pub(super) fn is_rect_node_shape(input: &Input, id: &str) -> bool {
    input
        .boxes
        .iter()
        .find(|b| b.id == id && b.role == BoxRole::Node)
        .is_some_and(|b| {
            matches!(
                b.shape.as_str(),
                "" | "rect" | "squareRect" | "roundedRect" | "rounded"
            )
        })
}

pub(super) fn simplify_ortho(raw: &[Point]) -> Vec<Point> {
    let mut out: Vec<Point> = Vec::with_capacity(raw.len());
    for &p in raw {
        if out.last() == Some(&p) {
            continue;
        }
        while let Some(&[a, b]) = out.last_chunk::<2>() {
            if ortho_monotone_collinear(a, b, p) {
                out.pop();
            } else {
                break;
            }
        }
        out.push(p);
    }
    out
}

fn ortho_monotone_collinear(a: Point, b: Point, c: Point) -> bool {
    if a.x == b.x && b.x == c.x {
        return (a.y <= b.y && b.y <= c.y) || (a.y >= b.y && b.y >= c.y);
    }
    if a.y == b.y && b.y == c.y {
        return (a.x <= b.x && b.x <= c.x) || (a.x >= b.x && b.x >= c.x);
    }
    false
}

pub(super) fn is_ortho_polyline(pts: &[Point]) -> bool {
    pts.len() >= 2
        && pts
            .windows(2)
            .all(|w| w[0] != w[1] && (w[0].x == w[1].x || w[0].y == w[1].y))
}

pub(super) fn count_ortho_bends(pts: &[Point]) -> usize {
    let mut dedup: Vec<Point> = Vec::with_capacity(pts.len());
    for &p in pts {
        if dedup.last() != Some(&p) {
            dedup.push(p);
        }
    }
    dedup
        .windows(3)
        .filter(|w| {
            let ux = i64::from(w[1].x) - i64::from(w[0].x);
            let uy = i64::from(w[1].y) - i64::from(w[0].y);
            let vx = i64::from(w[2].x) - i64::from(w[1].x);
            let vy = i64::from(w[2].y) - i64::from(w[1].y);
            ux * vy - uy * vx != 0 || ux * vx + uy * vy < 0
        })
        .count()
}

pub(super) fn manhattan_len(pts: &[Point]) -> i64 {
    pts.windows(2)
        .map(|w| {
            (i64::from(w[1].x) - i64::from(w[0].x)).abs()
                + (i64::from(w[1].y) - i64::from(w[0].y)).abs()
        })
        .sum()
}

pub(super) fn on_box_boundary(p: Point, r: Rect) -> bool {
    let (rx, ry, rw, rh) = (
        i64::from(r.x),
        i64::from(r.y),
        i64::from(r.w),
        i64::from(r.h),
    );
    let (px, py) = (i64::from(p.x), i64::from(p.y));
    rx <= px
        && px <= rx + rw
        && ry <= py
        && py <= ry + rh
        && (px == rx || px == rx + rw || py == ry || py == ry + rh)
}

pub(super) fn dump_ancestors<'a>(boxes: &'a [SceneBox], id: &str) -> Vec<&'a str> {
    let mut out = Vec::new();
    let Some(first) = boxes.iter().find(|b| b.id == id) else {
        return out;
    };
    if first.parent.is_empty() {
        return out;
    }
    let mut cur = first.parent.as_str();
    out.push(cur);
    for _ in 1..boxes.len() {
        let Some(found) = boxes.iter().find(|b| b.id == cur) else {
            break;
        };
        if found.parent.is_empty() {
            break;
        }
        cur = found.parent.as_str();
        out.push(cur);
    }
    out
}

pub(super) fn in_route_scope(boxes: &[SceneBox], from_id: &str, to_id: &str, box_id: &str) -> bool {
    box_id == from_id
        || box_id == to_id
        || dump_ancestors(boxes, from_id).contains(&box_id)
        || dump_ancestors(boxes, to_id).contains(&box_id)
}

pub(super) fn inflate_rect64(r: Rect, pad: i64) -> Option<Rect> {
    let x = i64::from(r.x) - pad;
    let y = i64::from(r.y) - pad;
    let w = i64::from(r.w) + 2 * pad;
    let h = i64::from(r.h) + 2 * pad;
    if w < 0
        || h < 0
        || x.abs() > COORD_LIMIT
        || y.abs() > COORD_LIMIT
        || (x + w).abs() > COORD_LIMIT
        || (y + h).abs() > COORD_LIMIT
    {
        return None;
    }
    Some(Rect {
        x: i32::try_from(x).ok()?,
        y: i32::try_from(y).ok()?,
        w: i32::try_from(w).ok()?,
        h: i32::try_from(h).ok()?,
    })
}

pub(super) fn polyline_hits_rect_open(pts: &[Point], r: Rect) -> bool {
    polyline_hits_rect(pts, r).unwrap_or(true)
}

fn min_seg_rect_gap(pts: &[Point], r: Rect) -> i64 {
    let (rx0, ry0) = (i64::from(r.x), i64::from(r.y));
    let (rx1, ry1) = (rx0 + i64::from(r.w), ry0 + i64::from(r.h));
    let mut best = COORD_LIMIT;
    for w in pts.windows(2) {
        if w[0] == w[1] {
            continue;
        }
        let ax0 = i64::from(w[0].x).min(i64::from(w[1].x));
        let ax1 = i64::from(w[0].x).max(i64::from(w[1].x));
        let ay0 = i64::from(w[0].y).min(i64::from(w[1].y));
        let ay1 = i64::from(w[0].y).max(i64::from(w[1].y));
        let g = 0i64
            .max(ax0 - rx1)
            .max(rx0 - ax1)
            .max(ay0 - ry1)
            .max(ry0 - ay1);
        best = best.min(g);
    }
    best
}

fn segs_collinear_overlap(a1: Point, a2: Point, b1: Point, b2: Point) -> bool {
    if a1.y == a2.y && b1.y == b2.y && a1.y == b1.y {
        let lo = i64::from(a1.x)
            .min(i64::from(a2.x))
            .max(i64::from(b1.x).min(i64::from(b2.x)));
        let hi = i64::from(a1.x)
            .max(i64::from(a2.x))
            .min(i64::from(b1.x).max(i64::from(b2.x)));
        return lo < hi;
    }
    if a1.x == a2.x && b1.x == b2.x && a1.x == b1.x {
        let lo = i64::from(a1.y)
            .min(i64::from(a2.y))
            .max(i64::from(b1.y).min(i64::from(b2.y)));
        let hi = i64::from(a1.y)
            .max(i64::from(a2.y))
            .min(i64::from(b1.y).max(i64::from(b2.y)));
        return lo < hi;
    }
    false
}

fn polylines_collinear_overlap(p: &[Point], q: &[Point]) -> bool {
    p.windows(2).any(|pw| {
        pw[0] != pw[1]
            && q.windows(2)
                .any(|qw| qw[0] != qw[1] && segs_collinear_overlap(pw[0], pw[1], qw[0], qw[1]))
    })
}

fn orient(p: Point, q: Point, r: Point) -> i64 {
    let v = (i64::from(q.x) - i64::from(p.x)) * (i64::from(r.y) - i64::from(p.y))
        - (i64::from(q.y) - i64::from(p.y)) * (i64::from(r.x) - i64::from(p.x));
    v.signum()
}

fn seg_proper_cross(a1: Point, a2: Point, b1: Point, b2: Point) -> bool {
    orient(a1, a2, b1) * orient(a1, a2, b2) == -1 && orient(b1, b2, a1) * orient(b1, b2, a2) == -1
}

pub(super) fn polyline_cross_count(p: &[Point], q: &[Point]) -> i64 {
    let mut n = 0i64;
    for pw in p.windows(2) {
        if pw[0] == pw[1] {
            continue;
        }
        for qw in q.windows(2) {
            if qw[0] != qw[1] && seg_proper_cross(pw[0], pw[1], qw[0], qw[1]) {
                n += 1;
            }
        }
    }
    n
}

pub(super) fn crossings_against_routes(routes: &[SceneRoute], idx: usize, pts: &[Point]) -> i64 {
    routes
        .iter()
        .enumerate()
        .filter(|&(j, _)| j != idx)
        .map(|(_, other)| polyline_cross_count(pts, &other.points))
        .sum()
}

pub(super) fn points_bounded(pts: &[Point]) -> bool {
    pts.iter()
        .all(|p| i64::from(p.x).abs() <= COORD_LIMIT && i64::from(p.y).abs() <= COORD_LIMIT)
}

pub(super) fn is_rank_x(direction: Direction) -> bool {
    matches!(direction, Direction::Lr | Direction::Rl)
}

pub(super) fn box_rank_span(r: Rect, rank_is_x: bool) -> (i64, i64) {
    if rank_is_x {
        (i64::from(r.x), i64::from(r.x) + i64::from(r.w))
    } else {
        (i64::from(r.y), i64::from(r.y) + i64::from(r.h))
    }
}

pub(super) fn box_cross_span(r: Rect, rank_is_x: bool) -> (i64, i64) {
    if rank_is_x {
        (i64::from(r.y), i64::from(r.y) + i64::from(r.h))
    } else {
        (i64::from(r.x), i64::from(r.x) + i64::from(r.w))
    }
}

pub(super) fn box_rank_face(r: Rect, rank_is_x: bool, dir: i64) -> i64 {
    let (lo, hi) = box_rank_span(r, rank_is_x);
    if dir > 0 { hi } else { lo }
}

pub(super) fn make_rank_cross_point(
    rank_coord: i64,
    cross_coord: i64,
    rank_is_x: bool,
) -> Option<Point> {
    if rank_coord.abs() > COORD_LIMIT || cross_coord.abs() > COORD_LIMIT {
        return None;
    }
    let r = i32::try_from(rank_coord).ok()?;
    let c = i32::try_from(cross_coord).ok()?;
    Some(if rank_is_x {
        Point { x: r, y: c }
    } else {
        Point { x: c, y: r }
    })
}

pub(super) fn retarget_edge_items(
    groups: &mut [Group],
    owner: &str,
    previous: &[Point],
    points: &[Point],
) {
    for group in groups {
        if group.role != GroupRole::Edge || group.owner != owner {
            continue;
        }
        for item in &mut group.items {
            match item {
                Item::Polyline(line) if line.shape.style == ShapeStyle::Edge => {
                    line.points.clear();
                    line.points.extend_from_slice(points);
                }
                Item::MarkerRef(marker) => {
                    if previous.first() == Some(&marker.at) {
                        let at = points.first().copied().unwrap_or(marker.at);
                        let nb = points.get(1).copied().unwrap_or(at);
                        marker.axis = marker_axis(nb, at);
                        marker.at = at;
                    } else if previous.last() == Some(&marker.at) {
                        let at = points.last().copied().unwrap_or(marker.at);
                        let nb = points
                            .len()
                            .checked_sub(2)
                            .and_then(|k| points.get(k).copied())
                            .unwrap_or(at);
                        marker.axis = marker_axis(nb, at);
                        marker.at = at;
                    }
                }
                _ => {}
            }
        }
    }
}

pub(super) fn straighten_vector_jogs(input: &Input, scene: &mut Scene) {
    if input.profile != Profile::Vector || !is_layered_kind(input.kind) {
        return;
    }
    let gap = 256i64;
    let count = scene.routes().len();
    for idx in 0..count {
        let Some(route) = scene.routes().get(idx) else {
            continue;
        };
        if !route.orthogonal
            || route.from == route.to
            || route.points.len() < 4
            || !edge_wire_matches_dump(scene, route)
        {
            continue;
        }
        let orig_bends = count_ortho_bends(&route.points);
        if orig_bends == 0 {
            continue;
        }
        let mut cur = simplify_ortho(&route.points);
        cur = collapse_interior_u_jogs(input, scene, idx, cur, gap);
        cur = slide_rect_start_stub(input, scene, idx, cur, gap);
        cur = slide_rect_end_stub(input, scene, idx, cur, gap);
        if count_ortho_bends(&cur) < orig_bends {
            let (id, previous) = (route.id.clone(), route.points.clone());
            if let Some(r_mut) = scene.routes_mut().get_mut(idx) {
                r_mut.points.clone_from(&cur);
            }
            retarget_edge_items(scene.items_mut(), &id, &previous, &cur);
        }
    }
}

fn edge_wire_matches_dump(scene: &Scene, route: &SceneRoute) -> bool {
    let (Some(&r_first), Some(&r_last)) = (route.points.first(), route.points.last()) else {
        return false;
    };
    for group in scene.items() {
        if group.role != GroupRole::Edge || group.owner != route.id {
            continue;
        }
        for item in &group.items {
            if let Item::Polyline(line) = item
                && line.shape.style == ShapeStyle::Edge
            {
                return line.points.len() >= 2
                    && line.points.first() == Some(&r_first)
                    && line.points.last() == Some(&r_last);
            }
        }
    }
    true
}

fn collapse_interior_u_jogs(
    input: &Input,
    scene: &Scene,
    idx: usize,
    mut cur: Vec<Point>,
    gap: i64,
) -> Vec<Point> {
    let Some(route) = scene.routes().get(idx) else {
        return cur;
    };
    let max_passes = cur.len() + 1;
    for _ in 0..max_passes {
        let Some(next) = try_collapse_one_u_jog(input, scene, idx, route, &cur, gap) else {
            break;
        };
        cur = next;
    }
    cur
}

fn try_collapse_one_u_jog(
    input: &Input,
    scene: &Scene,
    idx: usize,
    route: &SceneRoute,
    cur: &[Point],
    gap: i64,
) -> Option<Vec<Point>> {
    for k in 0..cur.len() {
        let Some(&[p0, p1, p2, p3, p4, p5]) = cur.get(k..k + 6).and_then(|s| s.first_chunk::<6>())
        else {
            break;
        };
        let cands = u_jog_candidates(input, route, cur, k, [p0, p1, p2, p3, p4, p5]);
        for cand in cands {
            if jog_candidate_ok(scene, idx, cur, &cand, gap) {
                return Some(cand);
            }
        }
    }
    None
}

fn u_jog_candidates(
    input: &Input,
    route: &SceneRoute,
    cur: &[Point],
    k: usize,
    pts: [Point; 6],
) -> Vec<Vec<Point>> {
    let [p0, p1, p2, p3, p4, p5] = pts;
    let prefix = cur.get(..k).unwrap_or_default();
    let suffix = cur.get(k + 6..).unwrap_or_default();
    let mut cands = Vec::new();
    if k >= 1 && k + 5 < cur.len().saturating_sub(1) {
        if p0.y == p1.y
            && p1.x == p2.x
            && p2.y == p3.y
            && p3.x == p4.x
            && p4.y == p5.y
            && p1.y == p4.y
        {
            let mut next = prefix.to_vec();
            next.extend([Point { x: p0.x, y: p2.y }, Point { x: p5.x, y: p2.y }]);
            next.extend_from_slice(suffix);
            cands.push(simplify_ortho(&next));
        } else if p0.x == p1.x
            && p1.y == p2.y
            && p2.x == p3.x
            && p3.y == p4.y
            && p4.x == p5.x
            && p1.x == p4.x
        {
            let mut next = prefix.to_vec();
            next.extend([Point { x: p2.x, y: p0.y }, Point { x: p2.x, y: p5.y }]);
            next.extend_from_slice(suffix);
            cands.push(simplify_ortho(&next));
        }
    }
    let head_ok = k > 0 || is_rect_node_shape(input, &route.from);
    let tail_ok = k + 5 < cur.len().saturating_sub(1) || is_rect_node_shape(input, &route.to);
    let flat_h = p0.y == p1.y
        && p1.x == p2.x
        && p2.y == p3.y
        && p3.x == p4.x
        && p4.y == p5.y
        && p0.y == p5.y;
    let flat_v = p0.x == p1.x
        && p1.y == p2.y
        && p2.x == p3.x
        && p3.y == p4.y
        && p4.x == p5.x
        && p0.x == p5.x;
    if head_ok && tail_ok && (flat_h || flat_v) {
        let mut next = prefix.to_vec();
        next.extend([p0, p5]);
        next.extend_from_slice(suffix);
        cands.push(simplify_ortho(&next));
    }
    cands
}

fn endpoint_free(routes: &[SceneRoute], idx: usize, pt: Point) -> bool {
    routes
        .iter()
        .enumerate()
        .all(|(j, r)| j == idx || (r.points.first() != Some(&pt) && r.points.last() != Some(&pt)))
}

fn slide_rect_start_stub(
    input: &Input,
    scene: &Scene,
    idx: usize,
    cur: Vec<Point>,
    gap: i64,
) -> Vec<Point> {
    let Some(route) = scene.routes().get(idx) else {
        return cur;
    };
    if cur.len() < 4 || !is_rect_node_shape(input, &route.from) {
        return cur;
    }
    let Some(fb) = scene
        .boxes()
        .iter()
        .find(|b| b.id == route.from && b.role == BoxRole::Node)
        .map(|b| b.rect)
    else {
        return cur;
    };
    let Some(&[p0, p1, p2]) = cur.first_chunk::<3>() else {
        return cur;
    };
    let head = slid_rect_endpoint(fb, p0, p1, p2, gap);
    let Some(head) = head.filter(|&pt| endpoint_free(scene.routes(), idx, pt)) else {
        return cur;
    };
    let mut raw = vec![head];
    raw.extend_from_slice(cur.get(2..).unwrap_or_default());
    let cand = simplify_ortho(&raw);
    if jog_candidate_ok(scene, idx, &cur, &cand, gap) {
        cand
    } else {
        cur
    }
}

fn slide_rect_end_stub(
    input: &Input,
    scene: &Scene,
    idx: usize,
    cur: Vec<Point>,
    gap: i64,
) -> Vec<Point> {
    let Some(route) = scene.routes().get(idx) else {
        return cur;
    };
    if cur.len() < 4 || !is_rect_node_shape(input, &route.to) {
        return cur;
    }
    let Some(tb) = scene
        .boxes()
        .iter()
        .find(|b| b.id == route.to && b.role == BoxRole::Node)
        .map(|b| b.rect)
    else {
        return cur;
    };
    let Some(&[p2, p1, p0]) = cur.last_chunk::<3>() else {
        return cur;
    };
    let tail = slid_rect_endpoint(tb, p0, p1, p2, gap);
    let Some(tail) = tail.filter(|&pt| endpoint_free(scene.routes(), idx, pt)) else {
        return cur;
    };
    let mut raw = cur
        .get(..cur.len().saturating_sub(2))
        .unwrap_or_default()
        .to_vec();
    raw.push(tail);
    let cand = simplify_ortho(&raw);
    if jog_candidate_ok(scene, idx, &cur, &cand, gap) {
        cand
    } else {
        cur
    }
}

fn slid_rect_endpoint(box_rect: Rect, p0: Point, p1: Point, p2: Point, gap: i64) -> Option<Point> {
    if p0.y == p1.y
        && p1.x == p2.x
        && (p0.x == box_rect.x || p0.x == box_rect.x + box_rect.w)
        && i64::from(box_rect.y) + gap <= i64::from(p2.y)
        && i64::from(p2.y) <= i64::from(box_rect.y) + i64::from(box_rect.h) - gap
    {
        return Some(Point { x: p0.x, y: p2.y });
    }
    if p0.x == p1.x
        && p1.y == p2.y
        && (p0.y == box_rect.y || p0.y == box_rect.y + box_rect.h)
        && i64::from(box_rect.x) + gap <= i64::from(p2.x)
        && i64::from(p2.x) <= i64::from(box_rect.x) + i64::from(box_rect.w) - gap
    {
        return Some(Point { x: p2.x, y: p0.y });
    }
    None
}

fn jog_candidate_ok(
    scene: &Scene,
    idx: usize,
    old_pts: &[Point],
    cand_pts: &[Point],
    gap: i64,
) -> bool {
    if !is_ortho_polyline(cand_pts) || !points_bounded(cand_pts) {
        return false;
    }
    if count_ortho_bends(cand_pts) >= count_ortho_bends(old_pts)
        || manhattan_len(cand_pts) > manhattan_len(old_pts)
    {
        return false;
    }
    let Some(route) = scene.routes().get(idx) else {
        return false;
    };
    jog_boxes_clear(scene, route, cand_pts, gap)
        && jog_headings_clear(scene, cand_pts, gap)
        && jog_labels_clear(scene.labels(), &route.id, old_pts, cand_pts, gap)
        && jog_routes_clear(scene.routes(), idx, old_pts, cand_pts)
}

fn jog_boxes_clear(scene: &Scene, route: &SceneRoute, cand_pts: &[Point], gap: i64) -> bool {
    let (Some(&first), Some(&last)) = (cand_pts.first(), cand_pts.last()) else {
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
    if (fb.exclusive && polyline_hits_rect_open(cand_pts, fb.rect))
        || (tb.exclusive && polyline_hits_rect_open(cand_pts, tb.rect))
    {
        return false;
    }
    for b in scene.boxes() {
        if b.id == route.from || b.id == route.to {
            continue;
        }
        let in_scope = in_route_scope(scene.boxes(), &route.from, &route.to, &b.id);
        if b.exclusive && !in_scope {
            let Some(padded) = inflate_rect64(b.rect, gap) else {
                return false;
            };
            if polyline_hits_rect_open(cand_pts, padded) {
                return false;
            }
        } else if b.role == BoxRole::Group
            && !b.exclusive
            && !in_scope
            && polyline_hits_rect_open(cand_pts, b.rect)
        {
            return false;
        }
    }
    true
}

fn jog_headings_clear(scene: &Scene, cand_pts: &[Point], gap: i64) -> bool {
    for group in scene.items() {
        if group.role != GroupRole::Group {
            continue;
        }
        for item in &group.items {
            if let Item::Text(text) = item
                && text.rect.w > 0
                && text.rect.h > 0
            {
                let Some(padded) = inflate_rect64(text.rect, gap) else {
                    return false;
                };
                if polyline_hits_rect_open(cand_pts, padded) {
                    return false;
                }
            }
        }
    }
    true
}

fn jog_labels_clear(
    labels: &[SceneLabel],
    owner: &str,
    old_pts: &[Point],
    cand_pts: &[Point],
    gap: i64,
) -> bool {
    for l in labels {
        if l.rect.w <= 0 || l.rect.h <= 0 {
            continue;
        }
        let Some(padded) = inflate_rect64(l.rect, gap) else {
            return false;
        };
        if polyline_hits_rect_open(cand_pts, padded) {
            return false;
        }
        if l.owner == owner
            && min_seg_rect_gap(cand_pts, l.rect) > gap.max(min_seg_rect_gap(old_pts, l.rect))
        {
            return false;
        }
    }
    true
}

fn jog_routes_clear(
    routes: &[SceneRoute],
    idx: usize,
    old_pts: &[Point],
    cand_pts: &[Point],
) -> bool {
    for (j, other) in routes.iter().enumerate() {
        if j == idx {
            continue;
        }
        if polylines_collinear_overlap(cand_pts, &other.points)
            && !polylines_collinear_overlap(old_pts, &other.points)
        {
            return false;
        }
    }
    crossings_against_routes(routes, idx, cand_pts)
        <= crossings_against_routes(routes, idx, old_pts)
}
