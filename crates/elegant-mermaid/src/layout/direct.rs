use std::collections::HashMap;

use super::input::Input;
use super::layered::pipeline::marker_axis;
use crate::geom::{Axis, Point, Rect};
use crate::scene::{BoxRole, GroupRole, Item, Profile, Scene, SceneRoute, ShapeStyle};

#[derive(Clone, Copy, Default)]
struct Span {
    x0: i64,
    y0: i64,
    x1: i64,
    y1: i64,
}

impl Span {
    fn occupied(r: Rect) -> Self {
        let x0 = i64::from(r.x);
        let y0 = i64::from(r.y);
        Self {
            x0,
            y0,
            x1: x0 + i64::from(r.w),
            y1: y0 + i64::from(r.h),
        }
    }

    fn path(points: &[Point]) -> Self {
        let Some((first, rest)) = points.split_first() else {
            return Self::default();
        };
        let (x, y) = (i64::from(first.x), i64::from(first.y));
        let mut s = Self {
            x0: x,
            x1: x,
            y0: y,
            y1: y,
        };
        for p in rest {
            s.x0 = s.x0.min(i64::from(p.x));
            s.x1 = s.x1.max(i64::from(p.x));
            s.y0 = s.y0.min(i64::from(p.y));
            s.y1 = s.y1.max(i64::from(p.y));
        }
        s
    }

    fn near(self, other: Self, gap: i64) -> bool {
        self.x0 < other.x1 + gap
            && other.x0 < self.x1 + gap
            && self.y0 < other.y1 + gap
            && other.y0 < self.y1 + gap
    }

    fn contains(self, inner: Self) -> bool {
        self.x0 <= inner.x0 && self.y0 <= inner.y0 && inner.x1 <= self.x1 && inner.y1 <= self.y1
    }

    fn faces(self, line: Self) -> bool {
        if line.x0 == line.x1 {
            self.x0 < line.x0 && line.x0 < self.x1 && (self.y1 == line.y0 || self.y0 == line.y1)
        } else {
            self.y0 < line.y0 && line.y0 < self.y1 && (self.x1 == line.x0 || self.x0 == line.x1)
        }
    }

    fn centered(self, axis: Axis, point: Point, gap: i64) -> bool {
        let (lo, hi, c) = match axis {
            Axis::X => (self.x0, self.x1, i64::from(point.x)),
            Axis::Y => (self.y0, self.y1, i64::from(point.y)),
        };
        c == lo + (hi - lo) / 2 && lo + gap < c && c + gap < hi
    }
}

fn tips(points: &[Point]) -> Option<[Point; 2]> {
    let [a, .., b] = points else { return None };
    Some([*a, *b])
}

fn corner(route: &SceneRoute) -> bool {
    let Some([a, b]) = tips(&route.points) else {
        return false;
    };
    if !route.orthogonal || route.from == route.to || (a.x == b.x) == (a.y == b.y) {
        return false;
    }
    if a.x == b.x {
        route.points.iter().any(|p| p.x != a.x)
    } else {
        route.points.iter().any(|p| p.y != a.y)
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Incident {
    first: usize,
    last: usize,
    count: usize,
}

struct Channel {
    gap: i32,
    port_gap: i64,
    edge_start: usize,
    paths: Vec<Span>,
}

pub(super) fn apply(input: &Input, scene: &mut Scene) {
    if matches!(
        input.kind,
        "sequence" | "gitgraph" | "railroad" | "treeview" | "timeline"
    ) {
        return;
    }
    if !scene.routes().iter().any(corner) {
        super::direct_straighten::straighten_vector_jogs(input, scene);
        return;
    }
    let Some(edge_start) = scene.items().iter().position(|g| g.role == GroupRole::Edge) else {
        super::direct_straighten::straighten_vector_jogs(input, scene);
        return;
    };
    let (gap, port_gap) = match input.profile {
        Profile::Vector => (4 * 64, 8 * 64),
        Profile::Cell => (1, 1),
    };
    let channel = Channel {
        gap,
        port_gap,
        edge_start,
        paths: scene
            .routes()
            .iter()
            .map(|r| Span::path(&r.points))
            .collect(),
    };
    channel.exchange(input, scene);
    for i in 0..scene.routes().len() {
        let Some(route) = scene.routes().get(i) else {
            continue;
        };
        if corner(route)
            && let Some(line) = tips(&route.points)
            && channel.clear(scene, line, [i, i])
        {
            channel.install(scene, i, line);
        }
    }
    super::direct_straighten::straighten_vector_jogs(input, scene);
}

fn ends(scene: &Scene, route: &SceneRoute) -> Option<[Span; 2]> {
    let find = |id: &str| {
        scene
            .boxes()
            .iter()
            .find(|b| b.role == BoxRole::Node && b.id == id)
            .map(|b| Span::occupied(b.rect))
    };
    Some([find(&route.from)?, find(&route.to)?])
}

fn clear_boxes(scene: &Scene, line: Span, route: &SceneRoute, gap: i64) -> bool {
    let Some([a, b]) = ends(scene, route) else {
        return false;
    };
    for node in scene.boxes() {
        if node.id == route.from || node.id == route.to {
            continue;
        }
        let other = Span::occupied(node.rect);
        if node.role == BoxRole::Group
            && !node.exclusive
            && (scene.dump_part().kind == "architecture" || other.contains(a) && other.contains(b))
        {
            continue;
        }
        if line.near(other, gap) {
            return false;
        }
    }
    true
}

fn clear_headings(scene: &Scene, line: Span, gap: i64) -> bool {
    scene
        .items()
        .iter()
        .filter(|g| g.role == GroupRole::Group)
        .flat_map(|g| &g.items)
        .all(|item| !matches!(item, Item::Text(t) if line.near(Span::occupied(t.rect), gap)))
}

impl Channel {
    fn clear(&self, scene: &Scene, line: [Point; 2], [i, j]: [usize; 2]) -> bool {
        let (Some(r), Some(peer)) = (scene.routes().get(i), scene.routes().get(j)) else {
            return false;
        };
        let span = Span::path(&line);
        if i == j && !ends(scene, r).is_some_and(|pair| pair.iter().all(|b| b.faces(span))) {
            return false;
        }
        if !clear_boxes(scene, span, r, i64::from(self.gap)) {
            return false;
        }
        for l in scene.labels() {
            if l.rect.w > 0
                && l.rect.h > 0
                && (l.owner == r.id
                    || l.owner == peer.id
                    || span.near(Span::occupied(l.rect), self.port_gap))
            {
                return false;
            }
        }
        for (k, &path) in self.paths.iter().enumerate() {
            if k != i && k != j && span.near(path, self.port_gap) {
                return false;
            }
        }
        scene.dump_part().kind != "architecture" || clear_headings(scene, span, i64::from(self.gap))
    }

    fn install(&self, scene: &mut Scene, i: usize, line: [Point; 2]) {
        let Some(original) = scene.routes().get(i).and_then(|r| tips(&r.points)) else {
            return;
        };
        let [first, last] = line;
        let preserve_outline = scene.profile() == Profile::Vector && line == original;
        if let Some(group) = scene.items_mut().get_mut(self.edge_start + i) {
            for item in &mut group.items {
                match item {
                    Item::Polyline(wire) if wire.shape.style == ShapeStyle::Edge => {
                        let painted =
                            if preserve_outline && let [start, .., end] = wire.points.as_slice() {
                                [*start, *end]
                            } else {
                                line
                            };
                        wire.points.clear();
                        wire.points.extend_from_slice(&painted);
                    }
                    Item::MarkerRef(marker) if marker.at == original[0] => {
                        marker.at = first;
                        marker.axis = marker_axis(last, first);
                    }
                    Item::MarkerRef(marker) if marker.at == original[1] => {
                        marker.at = last;
                        marker.axis = marker_axis(first, last);
                    }
                    _ => {}
                }
            }
        }
        if let Some(route) = scene.routes_mut().get_mut(i) {
            route.points.clear();
            route.points.extend_from_slice(&line);
        }
    }

    fn exchange(&self, input: &Input, scene: &mut Scene) {
        if !matches!(
            input.kind,
            "flowchart" | "state" | "class" | "requirement" | "agentflow" | "swimlane"
        ) {
            return;
        }
        let mut adjacent: HashMap<_, _> = input
            .boxes
            .iter()
            .filter(|b| {
                matches!(
                    b.shape.as_str(),
                    "" | "rect" | "squareRect" | "roundedRect" | "rounded"
                )
            })
            .map(|b| (b.id.as_str(), Incident::default()))
            .collect();
        for (i, r) in scene.routes().iter().enumerate() {
            for id in [&r.from, &r.to] {
                let Some(ports) = adjacent.get_mut(id.as_str()) else {
                    continue;
                };
                if ports.count == 0 {
                    ports.first = i;
                }
                ports.last = i;
                ports.count += 1;
            }
        }
        for i in 0..scene.routes().len() {
            let Some(r) = scene.routes().get(i) else {
                continue;
            };
            let Some(pair) = adjacent.get(r.from.as_str()) else {
                continue;
            };
            if pair.count == 2 && pair.first == i && adjacent.get(r.to.as_str()) == Some(pair) {
                self.pair(scene, i, pair.last);
            }
        }
    }

    fn pair(&self, scene: &mut Scene, i: usize, j: usize) {
        let (Some(a), Some(b)) = (scene.routes().get(i), scene.routes().get(j)) else {
            return;
        };
        if !reciprocal(a, b) {
            return;
        }
        let (Some([p, q]), Some([from, to])) = (tips(&a.points), ends(scene, a)) else {
            return;
        };
        let span = Span::path(&[p, q]);
        if !from.faces(span) || !to.faces(span) {
            return;
        }
        let axis = if p.y == q.y { Axis::Y } else { Axis::X };
        if !from.centered(axis, p, self.gap.into()) || !to.centered(axis, q, self.gap.into()) {
            return;
        }
        let shift = if p.y > q.y || p.x > q.x {
            -self.gap
        } else {
            self.gap
        };
        let left = [p, q].map(|p| shifted(axis, p, -shift));
        let right = [q, p].map(|p| shifted(axis, p, shift));
        if self.clear(scene, [left[0], right[0]], [i, j]) {
            self.install(scene, i, left);
            self.install(scene, j, right);
        }
    }
}

fn reciprocal(a: &SceneRoute, b: &SceneRoute) -> bool {
    a.from == b.to
        && a.to == b.from
        && a.orthogonal
        && b.orthogonal
        && (corner(a) || corner(b))
        && tips(&a.points).is_some_and(|[p, q]| tips(&b.points) == Some([q, p]))
}

fn shifted(axis: Axis, mut p: Point, shift: i32) -> Point {
    match axis {
        Axis::X => p.x += shift,
        Axis::Y => p.y += shift,
    }
    p
}
