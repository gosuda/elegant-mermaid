use super::{
    LayoutError,
    coords::{centered, heights, narrow, params, positions},
    graph::Proper,
};
use crate::geom::{Point, Rect};
use crate::layout::input::Input;
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoutingSegment {
    pub tail: usize,
    pub head: usize,
    pub decl: i32,
    pub slot: i32,
    pub source_x: i32,
    pub target_x: i32,
    pub edges: Vec<usize>,
    pub order: u8,
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RoutingGap {
    pub segments: Vec<RoutingSegment>,
    pub slots: i32,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Routing {
    pub gaps: Vec<RoutingGap>,
    pub source_x: Vec<i32>,
    pub target_x: Vec<i32>,
    pub segment: Vec<usize>,
    pub source_run: Vec<i32>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EdgeRoute {
    pub original: usize,
    pub points: Vec<Point>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Box {
    pub id: String,
    pub rect: Rect,
}

pub(super) struct RouteInput<'a> {
    pub proper: &'a Proper,
    pub layers: &'a [Vec<usize>],
    pub x: &'a [i32],
    pub model: Option<&'a Input>,
    pub returns: &'a [bool],
}

impl RouteInput<'_> {
    fn neighbour(&self, v: usize, edge: usize) -> usize {
        let e = self.proper.edges[edge];
        if e.tail == v { e.head } else { e.tail }
    }

    fn order_ports(&self, v: usize, edges: &mut [usize]) {
        edges.sort_unstable_by_key(|&edge| {
            let u = self.neighbour(v, edge);
            (self.x[u], self.proper.nodes[u].node.decl, u, edge)
        });
    }

    fn can_align(&self, v: usize) -> bool {
        let node = &self.proper.nodes[v];
        !node.dummy
            && node.edge == -1
            && node.node.h > 0
            && !self.model.is_some_and(|m| centered(m, node))
    }

    fn left(&self, u: usize) -> i64 {
        i64::from(self.x[u]) - i64::from(self.proper.nodes[u].node.w) / 2
    }
}

struct PortSide<'a, 'm> {
    input: &'a RouteInput<'m>,
    opposite: &'a [Vec<usize>],
}

struct PortSpan {
    left: i64,
    width: i64,
    count: i64,
    gap: i64,
}

impl PortSpan {
    fn column(&self, index: i64) -> Result<i64, LayoutError> {
        let n = (index + 1)
            .checked_mul(self.width)
            .ok_or(LayoutError::Overflow)?;
        Ok(self.left + n / (self.count + 1))
    }

    fn usable(&self, column: i64) -> bool {
        let inset = (self.width / 8).max(1);
        (self.left + inset..=self.left + self.width - inset).contains(&column)
    }

    fn fits(&self, index: i64, previous: i64, c: i64) -> Result<bool, LayoutError> {
        Ok(self.usable(c)
            && (index == 0 || c - previous >= self.gap)
            && (index + 1 == self.count || self.column(index + 1)? - c >= self.gap))
    }

    fn choose(
        &self,
        index: i64,
        previous: i64,
        candidate: Option<i64>,
    ) -> Result<i64, LayoutError> {
        if let Some(c) = candidate
            && self.fits(index, previous, c)?
        {
            return Ok(c);
        }
        self.column(index)
    }
}

impl PortSide<'_, '_> {
    fn facing_column(&self, v: usize, u: usize) -> Option<i64> {
        let node = &self.input.proper.nodes[u];
        let edges = &self.opposite[u];
        let first = *edges.first()?;
        if node.label {
            let original = self.input.proper.edges[first].original;
            let exterior = self.input.returns.get(original).copied().unwrap_or(false);
            return (!exterior).then(|| self.input.left(u));
        }
        if node.edge < -1 || (!node.dummy && self.input.model.is_some_and(|m| centered(m, node))) {
            return None;
        }
        (self.input.neighbour(u, first) == v && self.input.neighbour(u, *edges.last()?) == v)
            .then(|| i64::from(self.input.x[u]))
    }

    fn peer(&self, v: usize, edge: usize) -> Result<usize, LayoutError> {
        let p = self.input.proper;
        let chain = p
            .chains
            .get(p.edges[edge].original)
            .ok_or(LayoutError::Domain)?;
        let [first, .., last] = chain.as_slice() else {
            return Err(LayoutError::Domain);
        };
        let other = if *first == v { *last } else { *first };
        if other >= p.nodes.len() {
            return Err(LayoutError::Domain);
        }
        Ok(other)
    }

    fn paired_rails(
        &self,
        v: usize,
        edges: &[usize],
        span: &PortSpan,
    ) -> Result<bool, LayoutError> {
        let [first, .., last] = edges else {
            return Ok(true);
        };
        let (a, b) = (
            self.input.neighbour(v, *first),
            self.input.neighbour(v, *last),
        );
        let p = self.input.proper;
        if span.count != 2 || !p.nodes[a].label || !p.nodes[b].label {
            return Ok(true);
        }
        let (left, right) = (self.peer(v, *first)?, self.peer(v, *last)?);
        let (l, r) = (&p.nodes[left].node, &p.nodes[right].node);
        let x = self.input.x;
        let offset = i64::from(x[left]) + i64::from(x[right]) - 2 * i64::from(x[v]);
        if left == right
            || p.rank[left] != p.rank[right]
            || (l.w, l.h) != (r.w, r.h)
            || offset.abs() > 1
        {
            return Ok(true);
        }
        let (Some(start), Some(end)) = (self.facing_column(v, a), self.facing_column(v, b)) else {
            return Ok(false);
        };
        Ok(span.fits(0, span.left, start)? && span.fits(1, start, end)?)
    }

    fn assign(&self, v: usize, edges: &[usize], out: &mut [i32]) -> Result<(), LayoutError> {
        let Some(&first) = edges.first() else {
            return Ok(());
        };
        let input = self.input;
        let p = input.proper;
        let node = &p.nodes[v];
        let left = input.left(v);
        if node.label {
            return uniform_port(left, edges, out);
        }
        let groups = || edges.chunk_by(|&i, &j| input.neighbour(v, i) == input.neighbour(v, j));
        let count = i64::try_from(groups().count()).map_err(|_| LayoutError::Overflow)?;
        let span = PortSpan {
            left,
            width: i64::from(node.node.w),
            count,
            gap: i64::from(p.params.port_gap),
        };
        if count == 1 {
            let u = input.neighbour(v, first);
            let column = if input.can_align(v) && p.nodes[u].label && span.usable(input.left(u)) {
                input.left(u)
            } else {
                i64::from(input.x[v])
            };
            return uniform_port(column, edges, out);
        }
        let align = p.params.label_gutter() > 1
            && span.gap > 0
            && input.can_align(v)
            && self.paired_rails(v, edges, &span)?;
        let mut previous = left;
        for (j, group) in groups().enumerate() {
            let offer = if align {
                self.facing_column(v, input.neighbour(v, group[0]))
            } else {
                None
            };
            let index = i64::try_from(j).map_err(|_| LayoutError::Overflow)?;
            let column = span.choose(index, previous, offer)?;
            uniform_port(column, group, out)?;
            previous = column;
        }
        Ok(())
    }
}

fn uniform_port(column: i64, edges: &[usize], out: &mut [i32]) -> Result<(), LayoutError> {
    let port = narrow(column)?;
    for &i in edges {
        out[i] = port;
    }
    Ok(())
}

fn conflict(a: &RoutingSegment, b: &RoutingSegment) -> bool {
    a.source_x != a.target_x
        && b.source_x != b.target_x
        && a.source_x.min(a.target_x).max(b.source_x.min(b.target_x))
            <= a.source_x.max(a.target_x).min(b.source_x.max(b.target_x))
}
fn arc_key(s: &RoutingSegment, index: usize) -> (bool, i64, i32, u8, usize) {
    arc_key_from(s, index, s.source_x, s.target_x)
}
fn arc_key_from(
    s: &RoutingSegment,
    index: usize,
    from: i32,
    to: i32,
) -> (bool, i64, i32, u8, usize) {
    let right = to > from;
    let x = i64::from(from);
    (right, if right { -x } else { x }, s.decl, s.order, index)
}
fn is_return_source(s: &RoutingSegment) -> bool {
    s.edges.is_empty() && s.order == 0
}
fn up_column(s: &RoutingSegment) -> i32 {
    if is_return_source(s) {
        s.target_x
    } else {
        s.source_x
    }
}
fn down_column(s: &RoutingSegment) -> i32 {
    if is_return_source(s) {
        s.source_x
    } else {
        s.target_x
    }
}
fn slot_above(b: &RoutingSegment, a: &RoutingSegment) -> bool {
    if b.source_x == b.target_x || a.source_x == a.target_x {
        return false;
    }
    if b.edges.is_empty() && a.edges.is_empty() && b.target_x == a.target_x {
        return b.order > a.order;
    }
    up_column(b) == down_column(a)
}
fn isolated_return_sources(segments: &[RoutingSegment]) -> bool {
    let mut sources = 0usize;
    let mut source_left = i32::MAX;
    let mut other_right = None;
    for s in segments {
        if s.source_x == s.target_x {
            continue;
        }
        if is_return_source(s) {
            sources += 1;
            source_left = source_left.min(s.source_x.min(s.target_x));
        } else {
            other_right = other_right.max(Some(s.source_x.max(s.target_x)));
        }
    }
    sources >= 2 && other_right.is_none_or(|x| source_left > x)
}
fn slot_order(segments: &[RoutingSegment]) -> Result<Vec<usize>, LayoutError> {
    let isolated = isolated_return_sources(segments);
    let slot_key = |&i: &usize| {
        let s = &segments[i];
        if isolated {
            arc_key_from(s, i, up_column(s), down_column(s))
        } else {
            arc_key(s, i)
        }
    };
    let mut below: Vec<usize> = segments
        .iter()
        .map(|a| segments.iter().filter(|b| slot_above(a, b)).count())
        .collect();
    let mut placed = vec![false; segments.len()];
    let mut order = vec![0; segments.len()];
    for k in (0..segments.len()).rev() {
        let last = |free: bool| {
            (0..segments.len())
                .filter(|&i| !placed[i] && (!free || below[i] == 0))
                .max_by_key(slot_key)
        };
        let v = last(true)
            .or_else(|| last(false))
            .ok_or(LayoutError::Domain)?;
        placed[v] = true;
        order[k] = v;
        for (i, a) in segments.iter().enumerate() {
            if slot_above(a, &segments[v]) {
                below[i] -= 1;
            }
        }
    }
    Ok(order)
}
pub(crate) fn number_gap(g: &mut RoutingGap) -> Result<(), LayoutError> {
    let order = slot_order(&g.segments)?;
    g.slots = 0;
    for (k, &v) in order.iter().enumerate() {
        g.segments[v].slot = -1;
        if g.segments[v].source_x == g.segments[v].target_x {
            continue;
        }
        let mut slot = 0;
        for &u in &order[..k] {
            if conflict(&g.segments[u], &g.segments[v]) {
                slot = slot.max(
                    g.segments[u]
                        .slot
                        .checked_add(1)
                        .ok_or(LayoutError::Overflow)?,
                );
            }
        }
        g.segments[v].slot = slot;
        g.slots = g
            .slots
            .max(slot.checked_add(1).ok_or(LayoutError::Overflow)?);
    }
    Ok(())
}
fn column_cycle(segments: &[RoutingSegment], k: usize) -> bool {
    segments
        .iter()
        .enumerate()
        .any(|(j, s)| j != k && slot_above(&segments[k], s) && slot_above(s, &segments[k]))
}
fn free_column(segments: &[RoutingSegment], c: i32) -> bool {
    segments.iter().all(|s| s.source_x != c && s.target_x != c)
}
fn jog_column(
    sources: &[i32],
    segments: &[RoutingSegment],
    k: usize,
) -> Result<Option<i32>, LayoutError> {
    let own = sources[k];
    let tail = segments[k].tail;
    let (mut left, mut right) = (own, own);
    for (s, &x) in segments.iter().zip(sources) {
        if s.edges.is_empty() || s.tail != tail {
            continue;
        }
        if x < own && (left == own || x > left) {
            left = x;
        } else if x > own && (right == own || x < right) {
            right = x;
        }
    }
    let sides = if segments[k].target_x > own {
        [right, left]
    } else {
        [left, right]
    };
    for n in sides {
        let c = narrow(crate::geom::floor_div(i64::from(own) + i64::from(n), 2))?;
        if c != own && c != n && free_column(segments, c) {
            return Ok(Some(c));
        }
    }
    Ok(None)
}
pub(crate) fn jog_gap(r: &mut Routing, gap: usize) -> Result<(), LayoutError> {
    let segments = &r.gaps[gap].segments;
    if !(0..segments.len()).any(|k| !segments[k].edges.is_empty() && column_cycle(segments, k)) {
        return Ok(());
    }
    let sources: Vec<i32> = segments.iter().map(|s| s.source_x).collect();
    let mut order: Vec<usize> = (0..segments.len())
        .filter(|&k| !segments[k].edges.is_empty())
        .collect();
    order.sort_by_key(|&k| std::cmp::Reverse(arc_key(&segments[k], k)));
    for k in order {
        if !column_cycle(&r.gaps[gap].segments, k) {
            continue;
        }
        let Some(c) = jog_column(&sources, &r.gaps[gap].segments, k)? else {
            continue;
        };
        if r.source_run.is_empty() {
            r.source_run.clone_from(&r.source_x);
        }
        let segment = &mut r.gaps[gap].segments[k];
        segment.source_x = c;
        for &e in &segment.edges {
            r.source_run[e] = c;
        }
    }
    Ok(())
}
pub fn route(p: &Proper, layers: &[Vec<usize>], x: &[i32]) -> Result<Routing, LayoutError> {
    route_selected(p, layers, x, &[])
}

pub fn route_selected(
    p: &Proper,
    layers: &[Vec<usize>],
    x: &[i32],
    reversed: &[bool],
) -> Result<Routing, LayoutError> {
    route_edges(
        &RouteInput {
            proper: p,
            layers,
            x,
            model: None,
            returns: reversed,
        },
        reversed,
    )
}

pub(super) fn route_edges(
    input: &RouteInput<'_>,
    reversed: &[bool],
) -> Result<Routing, LayoutError> {
    let p = input.proper;
    let layers = input.layers;
    positions(p, layers)?;
    params(p)?;
    if input.x.len() != p.nodes.len() {
        return Err(LayoutError::Domain);
    }
    let mut r = Routing {
        gaps: vec![RoutingGap::default(); layers.len().saturating_sub(1)],
        source_x: vec![0; p.edges.len()],
        target_x: vec![0; p.edges.len()],
        segment: vec![usize::MAX; p.edges.len()],
        source_run: Vec::new(),
    };
    let mut incoming = vec![Vec::new(); p.nodes.len()];
    let mut outgoing = vec![Vec::new(); p.nodes.len()];
    for (i, e) in p.edges.iter().enumerate() {
        incoming[e.head].push(i);
        outgoing[e.tail].push(i);
    }
    for (v, (ins, outs)) in incoming.iter_mut().zip(&mut outgoing).enumerate() {
        input.order_ports(v, ins);
        input.order_ports(v, outs);
    }
    let source = PortSide {
        input,
        opposite: &incoming,
    };
    let target = PortSide {
        input,
        opposite: &outgoing,
    };
    for (v, (ins, outs)) in incoming.iter().zip(&outgoing).enumerate() {
        source.assign(v, outs, &mut r.source_x)?;
        target.assign(v, ins, &mut r.target_x)?;
    }
    collect_segments(&mut r, p, reversed)?;
    for g in &mut r.gaps {
        number_gap(g)?;
    }
    Ok(r)
}
fn collect_segments(r: &mut Routing, p: &Proper, reversed: &[bool]) -> Result<(), LayoutError> {
    for (i, e) in p.edges.iter().enumerate() {
        if reversed.get(e.original).copied().unwrap_or(false) {
            continue;
        }
        let rank = usize::try_from(p.rank[e.tail]).map_err(|_| LayoutError::Domain)?;
        let g = &mut r.gaps[rank];
        if let Some(j) = g
            .segments
            .iter()
            .position(|s| s.tail == e.tail && s.head == e.head)
        {
            g.segments[j].edges.push(i);
            g.segments[j].decl = g.segments[j].decl.min(e.decl);
            r.segment[i] = j;
        } else {
            r.segment[i] = g.segments.len();
            g.segments.push(RoutingSegment {
                tail: e.tail,
                head: e.head,
                decl: e.decl,
                slot: -1,
                source_x: r.source_x[i],
                target_x: r.target_x[i],
                edges: vec![i],
                order: 0,
            });
        }
    }
    Ok(())
}

pub fn route_points(
    p: &Proper,
    layers: &[Vec<usize>],
    x: &[i32],
    y: &[i32],
    rank_top: &[i32],
    r: &Routing,
    cluster_tops: &[usize],
) -> Result<(Vec<EdgeRoute>, Vec<Box>), LayoutError> {
    positions(p, layers)?;
    let d = params(p)?;
    if x.len() != p.nodes.len()
        || y.len() != p.nodes.len()
        || rank_top.len() != layers.len()
        || r.source_x.len() != p.edges.len()
        || r.target_x.len() != p.edges.len()
        || r.segment.len() != p.edges.len()
        || !(r.source_run.is_empty() || r.source_run.len() == p.edges.len())
    {
        return Err(LayoutError::Domain);
    }
    let h = heights(p, layers);
    let mut routes: Vec<_> = (0..p.chains.len())
        .map(|original| EdgeRoute {
            original,
            points: Vec::new(),
        })
        .collect();
    for (i, e) in p.edges.iter().enumerate() {
        if r.segment[i] == usize::MAX {
            continue;
        }
        let mut a = Point {
            x: r.source_x[i],
            y: narrow(i64::from(y[e.tail]) + i64::from(p.nodes[e.tail].node.h))?,
        };
        let mut b = Point {
            x: r.target_x[i],
            y: y[e.head],
        };
        let Some(chain) = p.chains.get(e.original) else {
            return Err(LayoutError::Domain);
        };
        let forward = p.rank[e.tail] < p.rank[e.head];
        let chain_start = if forward {
            chain.first() == Some(&e.tail)
        } else {
            chain.last() == Some(&e.head)
        };
        if chain_start {
            let start = if forward { e.tail } else { e.head };
            if cluster_tops.contains(&start) {
                let rank = usize::try_from(p.rank[start]).map_err(|_| LayoutError::Domain)?;
                if forward {
                    a.y = rank_top[rank];
                } else {
                    b.y = rank_top[rank];
                }
            }
        }
        let run = if r.source_run.is_empty() {
            a.x
        } else {
            r.source_run[i]
        };
        let mut points = vec![a, Point { x: run, y: a.y }];
        let rank = usize::try_from(p.rank[e.tail]).map_err(|_| LayoutError::Domain)?;
        let segment = r
            .gaps
            .get(rank)
            .and_then(|gap| gap.segments.get(r.segment[i]))
            .ok_or(LayoutError::Domain)?;
        if segment.slot >= 0 {
            let offset = i64::from(d.slot)
                .checked_mul(i64::from(segment.slot) + 1)
                .ok_or(LayoutError::Overflow)?;
            let mid = narrow(
                i64::from(rank_top[rank]) + i64::from(h[rank]) + offset + i64::from(d.slot) / 2,
            )?;
            points.push(Point { x: run, y: mid });
            points.push(Point { x: b.x, y: mid });
        }
        points.push(b);
        let out = &mut routes
            .get_mut(e.original)
            .ok_or(LayoutError::Domain)?
            .points;
        for pt in points {
            if out.last() != Some(&pt) {
                out.push(pt);
            }
        }
    }
    Ok((routes, Vec::new()))
}

#[cfg(test)]
mod tests {
    use super::super::{
        coords::{cross_coords, rank_coords},
        graph::{Edge, Graph, Node, Params},
        normalize::normalize,
        rank::rank,
    };
    use super::*;
    fn hand(n: usize, edges: &[(usize, usize)]) -> Result<(Proper, Vec<Vec<usize>>), LayoutError> {
        let g = Graph {
            nodes: (0..n)
                .map(|i| {
                    Ok(Node {
                        decl: i32::try_from(i).map_err(|_| LayoutError::Overflow)?,
                        w: 2048,
                        h: 1280,
                        ..Node::default()
                    })
                })
                .collect::<Result<_, _>>()?,
            edges: edges
                .iter()
                .enumerate()
                .map(|(i, &(tail, head))| {
                    Ok(Edge {
                        tail,
                        head,
                        decl: i32::try_from(i).map_err(|_| LayoutError::Overflow)?,
                        min_len: 1,
                        reversed: false,
                    })
                })
                .collect::<Result<_, _>>()?,
            params: Params::for_profile("vector")?,
        };
        let p = normalize(&g, &rank(&g)?.ranks)?;
        let mut layers = Vec::<Vec<usize>>::new();
        for (v, &r) in p.rank.iter().enumerate() {
            let r = usize::try_from(r).map_err(|_| LayoutError::Domain)?;
            layers.resize_with(layers.len().max(r + 1), Vec::new);
            layers[r].push(v);
        }
        Ok((p, layers))
    }
    #[test]
    fn layered_straight_route() -> Result<(), LayoutError> {
        let (p, l) = hand(2, &[(0, 1)])?;
        let x = cross_coords(&p, &l)?;
        let r = route(&p, &l, &x)?;
        let (y, t) = rank_coords(&p, &l, &r)?;
        let (es, _) = route_points(&p, &l, &x, &y, &t, &r, &[])?;
        assert_eq!(x, [0, 0]);
        assert_eq!(y, [0, 4352]);
        assert_eq!(
            es[0].points,
            [Point { x: 0, y: 1280 }, Point { x: 0, y: 4352 }]
        );
        Ok(())
    }
    #[test]
    fn layered_diamond_ports() -> Result<(), LayoutError> {
        let (p, l) = hand(4, &[(0, 1), (0, 2), (1, 3), (2, 3)])?;
        let x = cross_coords(&p, &l)?;
        assert_eq!(x, [1792, 0, 3584, 1792]);
        let r = route(&p, &l, &x)?;
        assert_eq!(r.source_x, [1450, 2133, 0, 3584]);
        assert_eq!(r.target_x, [0, 3584, 1450, 2133]);
        assert!(
            r.gaps.iter().all(|g| g.slots == 1),
            "layered_diamond_ports: input violates r.gaps.iter().all(|g| g.slots == 1); observed {:?}",
            r
        );
        let (y, t) = rank_coords(&p, &l, &r)?;
        let (es, _) = route_points(&p, &l, &x, &y, &t, &r, &[])?;
        let expected = [
            [(1450, 1280), (1450, 2432), (0, 2432), (0, 4352)],
            [(2133, 1280), (2133, 2432), (3584, 2432), (3584, 4352)],
            [(0, 5632), (0, 6784), (1450, 6784), (1450, 8704)],
            [(3584, 5632), (3584, 6784), (2133, 6784), (2133, 8704)],
        ];
        for (e, want) in es.iter().zip(expected) {
            assert_eq!(e.points, want.map(|(x, y)| Point { x, y }));
        }
        Ok(())
    }
    #[test]
    fn layered_three_ports() -> Result<(), LayoutError> {
        let (p, l) = hand(4, &[(0, 1), (0, 2), (0, 3)])?;
        assert_eq!(
            route(&p, &l, &[2000, 0, 2000, 4000])?.source_x,
            [1488, 2000, 2512]
        );
        Ok(())
    }
    #[test]
    fn layered_single_label_ports_respect_insets() -> Result<(), LayoutError> {
        let (mut p, l) = hand(3, &[(0, 1), (0, 1), (1, 2)])?;
        p.nodes[1].dummy = true;
        p.nodes[1].label = true;
        p.nodes[1].node.w = 5;
        for profile in ["cell", "vector"] {
            p.params = Params::for_profile(profile)?;
            for (width, anchor, port) in [
                (17, -7, 0),
                (17, -6, -6),
                (17, 1, 1),
                (17, 7, 7),
                (17, 8, 0),
                (5, -2, 0),
                (5, -1, -1),
                (5, 3, 0),
            ] {
                p.nodes[0].node.w = width;
                p.nodes[2].node.w = width;
                let r = route(&p, &l, &[0, anchor + 2, 0])?;
                assert_eq!(r.source_x, [port, port, anchor]);
                assert_eq!(r.target_x, [anchor, anchor, port]);
            }
        }
        Ok(())
    }
    #[test]
    fn layered_label_ports_exclude_proxies_and_dummies() -> Result<(), LayoutError> {
        let (mut p, l) = hand(3, &[(0, 1), (1, 2)])?;
        p.nodes[0].node.h = 0;
        p.nodes[1].dummy = true;
        p.nodes[1].label = true;
        p.nodes[2].dummy = true;
        let r = route(&p, &l, &[1024, 1536, 1024])?;
        assert_eq!(r.source_x, [1024, 512]);
        assert_eq!(r.target_x, [512, 1024]);
        p.nodes[0].node.h = 1280;
        p.nodes[0].edge = -4;
        let with_title = route(&p, &l, &[1024, 1536, 1024])?;
        assert_eq!(with_title.source_x[0], 1024);
        Ok(())
    }
    #[test]
    fn layered_multiple_neighbours_align_only_with_painted_gutters() -> Result<(), LayoutError> {
        let (mut p, l) = hand(4, &[(0, 1), (0, 2), (1, 3), (2, 3)])?;
        p.nodes[1].dummy = true;
        p.nodes[1].label = true;
        for gutter in [400, 512, 704] {
            let x = [1024, gutter + 1024, 6144, 1024];
            let forward = route(&p, &l, &x)?;
            let exterior = route_selected(&p, &l, &x, &[true, false, true, false])?;
            for (r, first) in [(forward, gutter), (exterior, 2048 / 3)] {
                assert_eq!(r.source_x, [first, 4096 / 3, gutter, 6144]);
                assert_eq!(r.target_x, [gutter, 6144, first, 4096 / 3]);
            }
        }
        Ok(())
    }
    fn seg(source_x: i32, target_x: i32, decl: i32) -> RoutingSegment {
        RoutingSegment {
            tail: 0,
            head: 0,
            decl,
            slot: -1,
            source_x,
            target_x,
            edges: vec![0],
            order: 0,
        }
    }
    fn lane_seg(source_x: i32, lane: i32, decl: i32, order: u8) -> RoutingSegment {
        RoutingSegment {
            tail: 0,
            head: 0,
            decl,
            slot: -1,
            source_x,
            target_x: lane,
            edges: Vec::new(),
            order,
        }
    }
    #[test]
    fn layered_arc_key_direction() {
        let cases = [
            (seg(900, 100, 5), seg(100, 900, 0)),
            (seg(300, 0, 1), seg(400, 100, 0)),
            (seg(400, 900, 1), seg(300, 800, 0)),
            (seg(300, 900, 0), seg(300, 800, 1)),
            (seg(300, 900, 4), seg(300, 800, 4)),
            (seg(300, 300, 7), seg(100, 900, 0)),
        ];
        for (a, b) in &cases {
            assert!(arc_key(a, 0) < arc_key(b, 1), "{a:?} {b:?}");
            assert!(arc_key(b, 1) > arc_key(a, 0), "{a:?} {b:?}");
        }
    }
    #[test]
    fn layered_gap_direction() -> Result<(), LayoutError> {
        let mut g = RoutingGap {
            segments: vec![
                seg(100, 900, 3),
                seg(100, 900, 3),
                seg(700, 200, 0),
                seg(300, 300, 1),
            ],
            slots: 0,
        };
        number_gap(&mut g)?;
        let slots: Vec<i32> = g.segments.iter().map(|s| s.slot).collect();
        assert_eq!(slots, [1, 2, 0, -1]);
        assert_eq!(g.slots, 3);
        Ok(())
    }
    #[test]
    fn layered_gap_shared_column() -> Result<(), LayoutError> {
        let cases = [
            ([seg(21, 15, 0), seg(15, 20, 1)], 1, 0),
            ([lane_seg(70, 87, 2, 0), lane_seg(65, 87, 2, 1)], 1, 0),
        ];
        for (segments, above, below) in cases {
            let mut g = RoutingGap {
                segments: segments.to_vec(),
                slots: 0,
            };
            number_gap(&mut g)?;
            assert!(
                g.segments[above].slot < g.segments[below].slot,
                "{:?}",
                g.segments
            );
        }
        Ok(())
    }
    fn number_by_old_key(g: &mut RoutingGap) {
        let mut order: Vec<usize> = (0..g.segments.len()).collect();
        order.sort_by_key(|&i| (g.segments[i].source_x, g.segments[i].decl, i));
        g.slots = 0;
        for (n, &i) in order.iter().enumerate() {
            if g.segments[i].source_x == g.segments[i].target_x {
                continue;
            }
            let slot = order[..n]
                .iter()
                .filter(|&&u| conflict(&g.segments[u], &g.segments[i]))
                .map(|&u| g.segments[u].slot + 1)
                .max()
                .unwrap_or(0);
            g.segments[i].slot = slot;
            g.slots = g.slots.max(slot + 1);
        }
    }
    fn orient(a: Point, b: Point, c: Point) -> i64 {
        let cross = (i64::from(b.x) - i64::from(a.x)) * (i64::from(c.y) - i64::from(a.y))
            - (i64::from(b.y) - i64::from(a.y)) * (i64::from(c.x) - i64::from(a.x));
        cross.signum()
    }
    fn crosses(s: &[Point], t: &[Point]) -> bool {
        orient(s[0], s[1], t[0]) * orient(s[0], s[1], t[1]) == -1
            && orient(t[0], t[1], s[0]) * orient(t[0], t[1], s[1]) == -1
    }
    fn crossings(routes: &[EdgeRoute]) -> usize {
        let mut count = 0;
        for (i, a) in routes.iter().enumerate() {
            for b in &routes[i + 1..] {
                count += a
                    .points
                    .windows(2)
                    .flat_map(|s| b.points.windows(2).filter(move |t| crosses(s, t)))
                    .count();
            }
        }
        count
    }
    fn edge_slots(p: &Proper, r: &Routing) -> Result<Vec<i32>, LayoutError> {
        (0..p.edges.len())
            .map(|i| {
                let gap =
                    usize::try_from(p.rank[p.edges[i].tail]).map_err(|_| LayoutError::Domain)?;
                Ok(r.gaps[gap].segments[r.segment[i]].slot)
            })
            .collect()
    }
    fn routed_crossings(
        p: &Proper,
        l: &[Vec<usize>],
        x: &[i32],
        r: &Routing,
    ) -> Result<usize, LayoutError> {
        let (y, t) = rank_coords(p, l, r)?;
        let (routes, _) = route_points(p, l, x, &y, &t, r, &[])?;
        Ok(crossings(&routes))
    }
    fn fan(
        edges: &[(usize, usize)],
        x: &[i32],
        want: &[i32],
        old: &[i32],
    ) -> Result<(), LayoutError> {
        let (p, l) = hand(5, edges)?;
        let r = route(&p, &l, x)?;
        assert_eq!(edge_slots(&p, &r)?, want);
        assert_eq!(routed_crossings(&p, &l, x, &r)?, 0);
        let mut r = route(&p, &l, x)?;
        r.gaps.iter_mut().for_each(number_by_old_key);
        assert_eq!(edge_slots(&p, &r)?, old);
        assert_eq!(routed_crossings(&p, &l, x, &r)?, 2);
        Ok(())
    }
    #[test]
    fn layered_fan_out_slot_order() -> Result<(), LayoutError> {
        fan(
            &[(0, 1), (0, 2), (0, 3), (0, 4)],
            &[5000, 0, 2000, 8000, 10000],
            &[0, 1, 1, 0],
            &[0, 1, 0, 1],
        )
    }
    #[test]
    fn layered_fan_in_slot_order() -> Result<(), LayoutError> {
        fan(
            &[(0, 4), (1, 4), (2, 4), (3, 4)],
            &[0, 2000, 8000, 10000, 5000],
            &[1, 0, 0, 1],
            &[0, 1, 0, 1],
        )
    }
    #[test]
    fn layered_coordinate_overflow() -> Result<(), LayoutError> {
        let (mut p, l) = hand(4, &[(0, 1), (0, 2), (0, 3)])?;
        p.params.node_gap = i32::MAX;
        assert_eq!(cross_coords(&p, &l), Err(LayoutError::Overflow));
        let (p, l) = hand(2, &[(0, 1)])?;
        let mut r = route(&p, &l, &[0, 0])?;
        r.gaps[0].slots = i32::MAX;
        assert_eq!(rank_coords(&p, &l, &r), Err(LayoutError::Overflow));
        Ok(())
    }
}
