use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};

use super::LayoutError;
use super::{Axis, Band, checked_add, narrow};
use crate::geom::{Point, Rect};
use crate::scene::{self, GroupRole, Item, Profile};

#[derive(Clone, Copy, PartialEq, Eq)]
struct GridPoint {
    cross: i64,
    rank: i64,
}

impl Axis {
    fn other(self) -> Self {
        match self {
            Self::X => Self::Y,
            Self::Y => Self::X,
        }
    }
    fn at(self, cross: i32, rank: i32) -> Point {
        match self {
            Self::X => Point { x: cross, y: rank },
            Self::Y => Point { x: rank, y: cross },
        }
    }
    fn grid(self, p: Point) -> GridPoint {
        GridPoint {
            cross: i64::from(self.value(p)),
            rank: i64::from(self.other().value(p)),
        }
    }
}

#[derive(Clone, Copy)]
struct Obstacle {
    cross0: i64,
    cross1: i64,
    rank0: i64,
    rank1: i64,
}

impl Obstacle {
    fn new(axis: Axis, r: Rect) -> Self {
        let cross0 = i64::from(axis.start(r));
        let rank0 = i64::from(axis.other().start(r));
        Self {
            cross0,
            cross1: cross0 + i64::from(axis.len(r)),
            rank0,
            rank1: rank0 + i64::from(axis.other().len(r)),
        }
    }
    fn padded(self, gap: i64) -> Self {
        Self {
            cross0: self.cross0 - gap,
            cross1: self.cross1 + gap,
            rank0: self.rank0 - gap,
            rank1: self.rank1 + gap,
        }
    }
    fn hits(&self, a: GridPoint, b: GridPoint) -> bool {
        (a.rank == b.rank
            && self.rank0 < a.rank
            && a.rank < self.rank1
            && a.cross.min(b.cross) < self.cross1
            && self.cross0 < a.cross.max(b.cross))
            || (a.cross == b.cross
                && self.cross0 < a.cross
                && a.cross < self.cross1
                && a.rank.min(b.rank) < self.rank1
                && self.rank0 < a.rank.max(b.rank))
    }
}

#[derive(Clone, Copy)]
struct Reservation {
    a: GridPoint,
    b: GridPoint,
    shared: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Channel {
    Separate,
    AllowOverlap,
}

impl GridPoint {
    fn bounded(self) -> bool {
        self.cross.abs() <= crate::geom::COORD_LIMIT && self.rank.abs() <= crate::geom::COORD_LIMIT
    }
    fn along(self, direction: usize) -> (i64, i64) {
        if direction < 2 {
            (self.cross, self.rank)
        } else {
            (self.rank, self.cross)
        }
    }
}

impl Reservation {
    fn crossed(&self, a: GridPoint, b: GridPoint, incoming: usize, outgoing: usize) -> bool {
        let (start, line) = a.along(outgoing);
        let (end, _) = b.along(outgoing);
        let (at, lo) = self.a.along(outgoing);
        let (other, hi) = self.b.along(outgoing);
        at == other
            && lo.min(hi) < line
            && line < lo.max(hi)
            && ((start.min(end) < at && at < start.max(end))
                || (incoming == outgoing && at == start))
    }
    fn overlaps(&self, a: GridPoint, b: GridPoint) -> bool {
        if a.rank == b.rank && self.a.rank == self.b.rank && a.rank == self.a.rank {
            return a.cross.min(b.cross).max(self.a.cross.min(self.b.cross))
                <= a.cross.max(b.cross).min(self.a.cross.max(self.b.cross));
        }
        if a.cross == b.cross && self.a.cross == self.b.cross && a.cross == self.a.cross {
            return a.rank.min(b.rank).max(self.a.rank.min(self.b.rank))
                <= a.rank.max(b.rank).min(self.a.rank.max(self.b.rank));
        }
        false
    }
}

struct Grid<'a> {
    cross: Vec<i64>,
    rank: Vec<i64>,
    obstacles: &'a [Obstacle],
    reserved: &'a [Reservation],
    channel: Channel,
}

impl<'a> Grid<'a> {
    fn new(
        obstacles: &'a [Obstacle],
        reserved: &'a [Reservation],
        channel: Channel,
        inflate: i64,
        ends: (GridPoint, GridPoint),
    ) -> Self {
        let (entry, exit) = ends;
        let mut cross = vec![entry.cross, exit.cross];
        let mut rank = vec![entry.rank, exit.rank];
        for o in obstacles {
            cross.extend([o.cross0 - inflate, o.cross1 + inflate]);
            rank.extend([o.rank0 - inflate, o.rank1 + inflate]);
        }
        cross.sort();
        cross.dedup();
        rank.sort();
        rank.dedup();
        Self {
            cross,
            rank,
            obstacles,
            reserved,
            channel,
        }
    }
    fn vertex(&self, p: GridPoint) -> usize {
        self.cross.partition_point(|&v| v < p.cross) * self.rank.len()
            + self.rank.partition_point(|&v| v < p.rank)
    }
    fn point(&self, v: usize) -> GridPoint {
        GridPoint {
            cross: self.cross[v / self.rank.len()],
            rank: self.rank[v % self.rank.len()],
        }
    }
    fn neighbour(&self, v: usize, movement: usize) -> Option<usize> {
        let i = v / self.rank.len();
        let j = v % self.rank.len();
        let (i, j) = match movement {
            0 => (i.checked_add(1)?, j),
            1 => (i.checked_sub(1)?, j),
            2 => (i, j.checked_add(1)?),
            _ => (i, j.checked_sub(1)?),
        };
        (i < self.cross.len() && j < self.rank.len()).then_some(i * self.rank.len() + j)
    }
    fn free(&self, a: GridPoint, b: GridPoint) -> bool {
        a.bounded()
            && b.bounded()
            && !self.obstacles.iter().any(|o| o.hits(a, b))
            && (self.channel == Channel::AllowOverlap
                || !self.reserved.iter().any(|r| !r.shared && r.overlaps(a, b)))
    }
}

struct Search<'a> {
    grid: &'a Grid<'a>,
    goal: usize,
    end_move: usize,
    bend: i64,
    cross_cost: i64,
    dist: BTreeMap<usize, i64>,
    pred: BTreeMap<usize, usize>,
    queue: BinaryHeap<Reverse<(i64, usize)>>,
    best: Option<(i64, usize)>,
}

impl Search<'_> {
    fn turn(&self, from: usize, to: usize) -> i64 {
        if from == to { 0 } else { self.bend }
    }
    fn heuristic(&self, v: usize) -> i64 {
        let p = self.grid.point(v);
        let g = self.grid.point(self.goal);
        (p.cross - g.cross).abs() + (p.rank - g.rank).abs()
    }
    fn advance(
        &self,
        cost: i64,
        a: GridPoint,
        b: GridPoint,
        last: usize,
        movement: usize,
    ) -> Result<i64, LayoutError> {
        let distance = (b.cross - a.cross).abs() + (b.rank - a.rank).abs();
        let cost = checked_add(cost, distance + self.turn(last, movement))?;
        if self.cross_cost == 0 {
            return Ok(cost);
        }
        let count = self
            .grid
            .reserved
            .iter()
            .filter(|r| r.crossed(a, b, last, movement))
            .count();
        let crossings = i64::try_from(count).map_err(|_| LayoutError::Overflow)?;
        checked_add(
            cost,
            self.cross_cost
                .checked_mul(crossings)
                .ok_or(LayoutError::Overflow)?,
        )
    }
    fn relax(&mut self, state: usize, cost: i64, movement: usize) -> Result<(), LayoutError> {
        let v = state / 4;
        let last = state % 4;
        if movement == (last ^ 1) {
            return Ok(());
        }
        let Some(w) = self.grid.neighbour(v, movement) else {
            return Ok(());
        };
        let a = self.grid.point(v);
        let b = self.grid.point(w);
        if !self.grid.free(a, b) {
            return Ok(());
        }
        let next = self.advance(cost, a, b, last, movement)?;
        let target = w * 4 + movement;
        if self.dist.get(&target).is_some_and(|&known| known <= next) {
            return Ok(());
        }
        self.dist.insert(target, next);
        self.pred.insert(target, state);
        self.queue
            .push(Reverse((checked_add(next, self.heuristic(w))?, target)));
        Ok(())
    }
    fn settle(&mut self, state: usize, cost: i64) -> Result<(), LayoutError> {
        if state / 4 == self.goal && state % 4 != (self.end_move ^ 1) {
            let p = self.grid.point(self.goal);
            let total = self.advance(cost, p, p, state % 4, self.end_move)?;
            if self.best.is_none_or(|(best, _)| total < best) {
                self.best = Some((total, state));
            }
        }
        for movement in 0..4 {
            self.relax(state, cost, movement)?;
        }
        Ok(())
    }
    fn run(mut self, start: usize, start_move: usize) -> Result<Option<Vec<usize>>, LayoutError> {
        let first = start * 4 + start_move;
        self.dist.insert(first, 0);
        self.queue.push(Reverse((self.heuristic(start), first)));
        while let Some(Reverse((priority, state))) = self.queue.pop() {
            if self.best.is_some_and(|(cost, _)| priority >= cost) {
                break;
            }
            let cost = priority - self.heuristic(state / 4);
            if self.dist.get(&state) != Some(&cost) {
                continue;
            }
            self.settle(state, cost)?;
        }
        let Some((_, mut state)) = self.best else {
            return Ok(None);
        };
        let mut path = Vec::new();
        loop {
            path.push(state / 4);
            match self.pred.get(&state) {
                Some(&previous) => state = previous,
                None => break,
            }
        }
        path.reverse();
        Ok(Some(path))
    }
}

struct Ends {
    source: Point,
    target: Point,
    entry: GridPoint,
    exit: GridPoint,
    start_move: usize,
    end_move: usize,
}

fn outward(axis: Axis, boxed: Rect, rank: i64) -> i64 {
    let start = i64::from(axis.other().start(boxed));
    if 2 * rank >= 2 * start + i64::from(axis.other().len(boxed)) {
        1
    } else {
        -1
    }
}

pub(super) struct Router {
    pub(super) axis: Axis,
    pub(super) slot: i64,
    pub(super) bend: i64,
}

impl Router {
    fn ends(
        &self,
        from: Rect,
        to: Rect,
        input: (&[Point], (i64, i64)),
    ) -> Result<Ends, LayoutError> {
        let (original, shifts) = input;
        let first = *original.first().ok_or(LayoutError::Domain)?;
        let last = *original.last().ok_or(LayoutError::Domain)?;
        let source = self
            .axis
            .with(first, narrow(i64::from(self.axis.value(first)) + shifts.0)?);
        let target = self
            .axis
            .with(last, narrow(i64::from(self.axis.value(last)) + shifts.1)?);
        let s = self.axis.grid(source);
        let t = self.axis.grid(target);
        let leave = outward(self.axis, from, s.rank);
        let enter = outward(self.axis, to, t.rank);
        Ok(Ends {
            source,
            target,
            entry: GridPoint {
                cross: s.cross,
                rank: s.rank + leave * self.slot,
            },
            exit: GridPoint {
                cross: t.cross,
                rank: t.rank + enter * self.slot,
            },
            start_move: if leave < 0 { 3 } else { 2 },
            end_move: if enter < 0 { 2 } else { 3 },
        })
    }

    fn points(
        &self,
        obstacles: &[Obstacle],
        reserved: &[Reservation],
        ends: &Ends,
        profile: Profile,
    ) -> Result<Vec<Point>, LayoutError> {
        let cross_cost = match profile {
            Profile::Vector => 5 * self.bend,
            Profile::Cell => 0,
        };
        let attempts = [
            (self.slot, Channel::Separate),
            (0, Channel::Separate),
            (self.slot, Channel::AllowOverlap),
            (0, Channel::AllowOverlap),
        ];
        for (inflate, channel) in attempts {
            let grid = Grid::new(
                obstacles,
                reserved,
                channel,
                inflate,
                (ends.entry, ends.exit),
            );
            let search = Search {
                grid: &grid,
                goal: grid.vertex(ends.exit),
                end_move: ends.end_move,
                bend: self.bend,
                cross_cost,
                dist: BTreeMap::new(),
                pred: BTreeMap::new(),
                queue: BinaryHeap::new(),
                best: None,
            };
            let Some(path) = search.run(grid.vertex(ends.entry), ends.start_move)? else {
                continue;
            };
            let points = polyline(self.axis, &grid, &path, ends)?;
            if points
                .windows(2)
                .all(|pair| grid.free(self.axis.grid(pair[0]), self.axis.grid(pair[1])))
            {
                return Ok(points);
            }
        }
        Err(LayoutError::Domain)
    }

    fn plan(
        &self,
        dump: &scene::Dump,
        bands: &[Band],
        route: &scene::SceneRoute,
        old: &[Point],
    ) -> Result<Option<Ends>, LayoutError> {
        let band = |id: &str| {
            bands
                .iter()
                .position(|b| b.id == id || b.members.iter().any(|m| m == id))
        };
        let (Some(from), Some(to)) = (band(&route.from), band(&route.to)) else {
            return Ok(None);
        };
        if from == to || old.len() < 2 {
            return Ok(None);
        }
        let (Some(fb), Some(tb)) = (
            dump.boxes.iter().find(|b| b.id == route.from),
            dump.boxes.iter().find(|b| b.id == route.to),
        ) else {
            return Ok(None);
        };
        self.ends(
            fb.rect,
            tb.rect,
            (old, (bands[from].shift, bands[to].shift)),
        )
        .map(Some)
    }

    /// The segments route `i` receives: the final points of earlier routes, the
    /// kept points of routes the router does not reroute, and the fixed end stubs
    /// of later routes, each marked when it shares an endpoint with route `i`.
    fn reservations(
        &self,
        routes: &[scene::SceneRoute],
        plans: &[Option<Ends>],
        i: usize,
        profile: Profile,
    ) -> Vec<Reservation> {
        let route = &routes[i];
        let mut out = Vec::new();
        for (j, other) in routes.iter().enumerate() {
            if j == i {
                continue;
            }
            let shared = route.from == other.from
                || route.from == other.to
                || route.to == other.from
                || route.to == other.to;
            if shared && profile == Profile::Cell {
                continue;
            }
            if let (true, Some(ends)) = (j > i, &plans[j]) {
                reserve(&mut out, self.axis.grid(ends.source), ends.entry, shared);
                reserve(&mut out, ends.exit, self.axis.grid(ends.target), shared);
                continue;
            }
            for pair in other.points.windows(2) {
                reserve(
                    &mut out,
                    self.axis.grid(pair[0]),
                    self.axis.grid(pair[1]),
                    shared,
                );
            }
        }
        out
    }

    /// Reroutes every cross-band route in route order. In the cell profile,
    /// where two collinear routes merge into one line of glyphs, a route also
    /// avoids running along the routes it shares no endpoint with.
    pub(super) fn run(
        &self,
        dump: &mut scene::Dump,
        items: &mut [scene::Group],
        input: (&[Band], &[Vec<Point>]),
        fixed: &[Rect],
    ) -> Result<(), LayoutError> {
        let (bands, original) = input;
        let cell = dump.options.profile == Profile::Cell;
        let text: Vec<_> = if cell {
            text_obstacles(self.axis, items)?
        } else {
            fixed
                .iter()
                .map(|&rect| Obstacle::new(self.axis, rect).padded(self.slot / 3))
                .collect()
        };
        let mut plans = Vec::with_capacity(dump.routes.len());
        for (route, old) in dump.routes.iter().zip(original) {
            plans.push(self.plan(dump, bands, route, old)?);
        }
        for (i, plan) in plans.iter().enumerate() {
            let Some(ends) = plan else {
                continue;
            };
            let (from, to) = (&dump.routes[i].from, &dump.routes[i].to);
            let obstacles: Vec<Obstacle> = dump
                .boxes
                .iter()
                .filter(|b| {
                    let endpoint = &b.id == from || &b.id == to;
                    let protect = !cell && b.role == scene::BoxRole::Node;
                    b.exclusive && (!endpoint || protect)
                })
                .map(|b| Obstacle::new(self.axis, b.rect))
                .chain(text.iter().copied())
                .collect();
            let reserved = self.reservations(&dump.routes, &plans, i, dump.options.profile);
            let points = self.points(&obstacles, &reserved, ends, dump.options.profile)?;
            replace(items, &mut dump.routes[i], points);
        }
        Ok(())
    }
}

fn reserve(out: &mut Vec<Reservation>, a: GridPoint, b: GridPoint, shared: bool) {
    if a == b || (a.rank != b.rank && a.cross != b.cross) {
        return;
    }
    out.push(Reservation { a, b, shared });
}

fn text_obstacles(axis: Axis, items: &[scene::Group]) -> Result<Vec<Obstacle>, LayoutError> {
    let labels = items
        .iter()
        .flat_map(|group| &group.items)
        .filter_map(|item| match item {
            Item::Text(text) => Some(text),
            _ => None,
        });
    let mut obstacles = Vec::new();
    for label in labels {
        for line in crate::cells::place::positioned_lines(label) {
            let line = line?;
            if line.rect.w == 0 {
                continue;
            }
            obstacles.push(Obstacle::new(axis, line.rect).padded(1));
        }
    }
    Ok(obstacles)
}

fn polyline(
    axis: Axis,
    grid: &Grid<'_>,
    path: &[usize],
    ends: &Ends,
) -> Result<Vec<Point>, LayoutError> {
    let mut raw = Vec::with_capacity(path.len() + 2);
    raw.push(ends.source);
    for &v in path {
        let p = grid.point(v);
        raw.push(axis.at(narrow(p.cross)?, narrow(p.rank)?));
    }
    raw.push(ends.target);
    Ok(simplify(raw))
}

pub(super) fn simplify(raw: impl IntoIterator<Item = Point>) -> Vec<Point> {
    let mut points: Vec<Point> = Vec::new();
    for p in raw {
        if points.last() == Some(&p) {
            continue;
        }
        while points.len() >= 2 {
            let Some([a, b]) = points.last_chunk::<2>() else {
                break;
            };
            if !((a.x == b.x && b.x == p.x) || (a.y == b.y && b.y == p.y)) {
                break;
            }
            points.pop();
        }
        points.push(p);
    }
    points
}

fn replace(items: &mut [scene::Group], route: &mut scene::SceneRoute, points: Vec<Point>) {
    for group in items {
        if group.role != GroupRole::Edge || group.owner != route.id {
            continue;
        }
        for item in &mut group.items {
            match item {
                Item::Polyline(line) => line.points.clone_from(&points),
                Item::MarkerRef(marker) => {
                    if route.points.first() == Some(&marker.at) {
                        if let Some(&first) = points.first() {
                            marker.at = first;
                        }
                    } else if route.points.last() == Some(&marker.at)
                        && let Some(&last) = points.last()
                    {
                        marker.at = last;
                    }
                }
                _ => {}
            }
        }
    }
    route.points = points;
}

#[cfg(test)]
mod tests;
