package layered

import (
	"cmp"
	"math"
	"slices"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

type RoutingSegment struct {
	Tail, Head, Decl, Slot int32
	SourceX, TargetX       int32
	Edges                  []int32
	Order                  int32
}
type RoutingGap struct {
	Segments []RoutingSegment
	Slots    int32
}
type Routing struct {
	Gaps              []RoutingGap
	SourceX, TargetX  []int32
	Segment           []int32
	Reversed          []ReversedRun
	SourceRunX        []int32
	ClusterBounds     []horizontalSpan
	LabelReservations []LabelReservation
}
type EdgeRoute struct {
	Original int32
	ID       string
	Points   []geom.Point
}
type Box struct {
	ID   string
	Rect geom.Rect
	Role scene.BoxRole
}
type routeGeometry struct {
	p                  *Proper
	r                  *Routing
	x, y, top, heights []int32
	layers             [][]int32
	slot               int32
}

func portNeighbour(p *Proper, v, i int32) int32 {
	e := p.Edges[i]
	if e.Tail == v {
		return e.Head
	}
	return e.Tail
}

func sortPortEdges(p *Proper, v int32, edges []int32, x []int32) {
	if len(edges) < 2 {
		return
	}
	slices.SortFunc(edges, func(a, b int32) int {
		na, nb := portNeighbour(p, v, a), portNeighbour(p, v, b)
		return cmp.Or(cmp.Compare(x[na], x[nb]), cmp.Compare(p.Nodes[na].Decl, p.Nodes[nb].Decl), cmp.Compare(na, nb), cmp.Compare(a, b))
	})
}

func (node *ProperNode) alignsPorts() bool {
	return !node.Dummy && node.Border == BorderNone && node.H > 0 && !node.CenterPort
}

func singlePort(p *Proper, x []int32, v, neighbour int32) int64 {
	node, next := &p.Nodes[v], &p.Nodes[neighbour]
	center := int64(x[v])
	if !node.alignsPorts() || next.Label == nil {
		return center
	}
	width := int64(node.W)
	left := center - width/2
	inset := max(int64(1), width/8)
	anchor := int64(x[neighbour]) - int64(next.W)/2
	if anchor < left+inset || anchor > left+width-inset {
		return center
	}
	return anchor
}

type portSide struct {
	p        *Proper
	x        []int32
	opposite [][]int32
}

func (side portSide) facingColumn(v, u int32) (int64, bool) {
	node := &side.p.Nodes[u]
	facing := side.opposite[u]
	if node.Label != nil {
		return int64(side.x[u]) - int64(node.W)/2, drawChain(side.p, side.p.Edges[facing[0]])
	}
	if node.Border != BorderNone || node.CenterPort {
		return 0, false
	}
	return int64(side.x[u]), portNeighbour(side.p, u, facing[0]) == v && portNeighbour(side.p, u, facing[len(facing)-1]) == v
}

type portSpan struct {
	left, width, count, gap int64
}

func (span portSpan) column(index int64) int64 {
	return span.left + (index+1)*span.width/(span.count+1)
}

func (span portSpan) fits(index, previous, column int64) bool {
	inset := max(int64(1), span.width/8)
	return span.left+inset <= column && column <= span.left+span.width-inset &&
		(index == 0 || column-previous >= span.gap) &&
		(index+1 == span.count || span.column(index+1)-column >= span.gap)
}

func uniformPort(column int64, edges, out []int32) error {
	port, err := coordinate(column)
	if err != nil {
		return err
	}
	for _, i := range edges {
		out[i] = port
	}
	return nil
}

func (side portSide) portCount(v int32, edges []int32) int64 {
	count := int64(1)
	for i := 1; i < len(edges); i++ {
		if portNeighbour(side.p, v, edges[i]) != portNeighbour(side.p, v, edges[i-1]) {
			count++
		}
	}
	return count
}

func (side portSide) assign(v int32, edges, out []int32) error {
	if len(edges) == 0 {
		return nil
	}
	node := &side.p.Nodes[v]
	width := int64(node.W)
	left := int64(side.x[v]) - width/2
	if node.Label != nil {
		return uniformPort(left, edges, out)
	}
	count := side.portCount(v, edges)
	if count == 1 {
		return uniformPort(singlePort(side.p, side.x, v, portNeighbour(side.p, v, edges[0])), edges, out)
	}
	span := portSpan{left, width, count, int64(side.p.PortGap)}
	return side.spread(v, edges, out, span)
}

func (side portSide) peer(v, edge int32) (int32, error) {
	id := side.p.Edges[edge].Original
	if !validIndex(id, len(side.p.Chains)) || len(side.p.Chains[id]) < 2 {
		return 0, ErrGraph
	}
	chain := side.p.Chains[id]
	other := chain[0]
	if other == v {
		other = chain[len(chain)-1]
	}
	if !validIndex(other, len(side.p.Nodes)) {
		return 0, ErrGraph
	}
	return other, nil
}

func (side portSide) matchingPeers(v, a, b int32) bool {
	p := side.p
	left, right := &p.Nodes[a], &p.Nodes[b]
	delta := int64(side.x[a]) + int64(side.x[b]) - 2*int64(side.x[v])
	return a != b && p.Rank[a] == p.Rank[b] && left.W == right.W && left.H == right.H && delta >= -1 && delta <= 1
}

func (side portSide) alignFace(v int32, edges []int32, span portSpan) (bool, error) {
	if side.p.LabelGutter <= 1 || span.gap <= 0 || !side.p.Nodes[v].alignsPorts() {
		return false, nil
	}
	if span.count != 2 {
		return true, nil
	}
	p := side.p
	a := portNeighbour(p, v, edges[0])
	b := portNeighbour(p, v, edges[len(edges)-1])
	if p.Nodes[a].Label == nil || p.Nodes[b].Label == nil {
		return true, nil
	}
	left, err := side.peer(v, edges[0])
	if err != nil {
		return false, err
	}
	right, err := side.peer(v, edges[len(edges)-1])
	if err != nil {
		return false, err
	}
	if !side.matchingPeers(v, left, right) {
		return true, nil
	}
	return side.bothFit(v, a, b, span), nil
}

func (side portSide) bothFit(v, a, b int32, span portSpan) bool {
	first, ok := side.facingColumn(v, a)
	last, offered := side.facingColumn(v, b)
	return ok && offered && span.fits(0, span.left, first) && span.fits(1, first, last)
}

func (side portSide) spread(v int32, edges, out []int32, span portSpan) error {
	align, err := side.alignFace(v, edges, span)
	if err != nil {
		return err
	}
	previous := span.left
	for j := int64(0); len(edges) != 0; j++ {
		u := portNeighbour(side.p, v, edges[0])
		end := 1
		for end < len(edges) && portNeighbour(side.p, v, edges[end]) == u {
			end++
		}
		column := span.column(j)
		if align {
			if c, ok := side.facingColumn(v, u); ok && span.fits(j, previous, c) {
				column = c
			}
		}
		if err := uniformPort(column, edges[:end], out); err != nil {
			return err
		}
		previous, edges = column, edges[end:]
	}
	return nil
}

func routingPorts(p *Proper, x []int32, r *Routing) error {
	incoming, outgoing := make([][]int32, len(p.Nodes)), make([][]int32, len(p.Nodes))
	for i, e := range p.Edges {
		if e.Original < 0 {
			continue
		}
		incoming[e.Head] = append(incoming[e.Head], int32(i))
		outgoing[e.Tail] = append(outgoing[e.Tail], int32(i))
	}
	for v := range p.Nodes {
		sortPortEdges(p, int32(v), incoming[v], x)
		sortPortEdges(p, int32(v), outgoing[v], x)
	}
	source, target := portSide{p, x, incoming}, portSide{p, x, outgoing}
	for v := range p.Nodes {
		if err := source.assign(int32(v), outgoing[v], r.SourceX); err != nil {
			return err
		}
		if err := target.assign(int32(v), incoming[v], r.TargetX); err != nil {
			return err
		}
	}
	return nil
}

func addRoutingSegment(p *Proper, r *Routing, i int) {
	e := p.Edges[i]
	gap := &r.Gaps[p.Rank[e.Tail]]
	for j := range gap.Segments {
		s := &gap.Segments[j]
		if s.Tail == e.Tail && s.Head == e.Head {
			s.Edges = append(s.Edges, int32(i))
			s.Decl = min(s.Decl, e.Decl)
			r.Segment[i] = int32(j)
			return
		}
	}
	r.Segment[i] = int32(len(gap.Segments))
	gap.Segments = append(gap.Segments, RoutingSegment{Tail: e.Tail, Head: e.Head, Decl: e.Decl, Slot: -1, SourceX: r.sourceRun(i), TargetX: r.TargetX[i], Edges: []int32{int32(i)}})
}

func routingConflict(a, b RoutingSegment) bool {
	if a.SourceX == a.TargetX || b.SourceX == b.TargetX {
		return false
	}
	return max(min(a.SourceX, a.TargetX), min(b.SourceX, b.TargetX)) <= min(max(a.SourceX, a.TargetX), max(b.SourceX, b.TargetX))
}

func directionClass(s RoutingSegment) int {
	if s.TargetX > s.SourceX {
		return 1
	}
	return 0
}

func segmentOrder(a, b RoutingSegment) int {
	class := cmp.Compare(directionClass(a), directionClass(b))
	if class != 0 {
		return class
	}
	source := cmp.Compare(a.SourceX, b.SourceX)
	if directionClass(a) == 1 {
		source = -source
	}
	return cmp.Or(source, cmp.Compare(a.Decl, b.Decl), cmp.Compare(a.Order, b.Order))
}

func (s RoutingSegment) returnsFromLane() bool { return len(s.Edges) == 0 && s.Order == 0 }

func upColumn(s RoutingSegment) int32 {
	if s.returnsFromLane() {
		return s.TargetX
	}
	return s.SourceX
}

func downColumn(s RoutingSegment) int32 {
	if s.returnsFromLane() {
		return s.SourceX
	}
	return s.TargetX
}

func slotAbove(b, a RoutingSegment) bool {
	if b.SourceX == b.TargetX || a.SourceX == a.TargetX {
		return false
	}
	if len(b.Edges) == 0 && len(a.Edges) == 0 && b.TargetX == a.TargetX {
		return b.Order > a.Order
	}
	return upColumn(b) == downColumn(a)
}

func slotPriority(segments []RoutingSegment) func(RoutingSegment, RoutingSegment) int {
	left, right := int64(math.MaxInt64), int64(math.MinInt64)
	returns := 0
	for _, s := range segments {
		if s.SourceX == s.TargetX {
			continue
		}
		if s.returnsFromLane() {
			left = min(left, int64(min(s.SourceX, s.TargetX)))
			returns++
		} else {
			right = max(right, int64(max(s.SourceX, s.TargetX)))
		}
	}
	if returns >= 2 && left > right {
		return downwardOrder
	}
	return segmentOrder
}
func downwardOrder(a, b RoutingSegment) int {
	a.SourceX, a.TargetX = upColumn(a), downColumn(a)
	b.SourceX, b.TargetX = upColumn(b), downColumn(b)
	return segmentOrder(a, b)
}

func lastSegment(segments []RoutingSegment, priority func(RoutingSegment, RoutingSegment) int, eligible func(int) bool) int {
	v := -1
	for i := range segments {
		if eligible(i) && (v < 0 || priority(segments[i], segments[v]) >= 0) {
			v = i
		}
	}
	return v
}

func slotOrder(segments []RoutingSegment) []int {
	priority := slotPriority(segments)
	below := make([]int, len(segments))
	for i, a := range segments {
		for _, b := range segments {
			if slotAbove(a, b) {
				below[i]++
			}
		}
	}
	order := make([]int, len(segments))
	placed := make([]bool, len(segments))
	for k := len(segments) - 1; k >= 0; k-- {
		v := lastSegment(segments, priority, func(i int) bool { return !placed[i] && below[i] == 0 })
		if v < 0 {
			v = lastSegment(segments, priority, func(i int) bool { return !placed[i] })
		}
		placed[v] = true
		order[k] = v
		for i, a := range segments {
			if slotAbove(a, segments[v]) {
				below[i]--
			}
		}
	}
	return order
}

func numberRoutingGap(gap *RoutingGap) {
	order := slotOrder(gap.Segments)
	gap.Slots = 0
	for k, v := range order {
		s := &gap.Segments[v]
		s.Slot = -1
		if s.SourceX == s.TargetX {
			continue
		}
		s.Slot = 0
		for _, u := range order[:k] {
			if routingConflict(gap.Segments[u], *s) {
				s.Slot = max(s.Slot, gap.Segments[u].Slot+1)
			}
		}
		gap.Slots = max(gap.Slots, s.Slot+1)
	}
}

func columnCycle(segments []RoutingSegment, k int) bool {
	for j := range segments {
		if j != k && slotAbove(segments[k], segments[j]) && slotAbove(segments[j], segments[k]) {
			return true
		}
	}
	return false
}

func freeColumn(segments []RoutingSegment, c int32) bool {
	for _, s := range segments {
		if s.SourceX == c || s.TargetX == c {
			return false
		}
	}
	return true
}

func tailNeighbours(sources []int32, segments []RoutingSegment, k int) (left, right int32) {
	own, tail := sources[k], segments[k].Tail
	left, right = own, own
	for i, s := range segments {
		if len(s.Edges) == 0 || s.Tail != tail {
			continue
		}
		if x := sources[i]; x < own && (left == own || x > left) {
			left = x
		} else if x > own && (right == own || x < right) {
			right = x
		}
	}
	return left, right
}

func jogColumn(sources []int32, segments []RoutingSegment, k int) (int32, bool) {
	own := sources[k]
	left, right := tailNeighbours(sources, segments, k)
	sides := [2]int32{left, right}
	if segments[k].TargetX > own {
		sides = [2]int32{right, left}
	}
	for _, n := range sides {
		c := int32(geom.FloorDiv(int64(own)+int64(n), 2))
		if c != own && c != n && freeColumn(segments, c) {
			return c, true
		}
	}
	return 0, false
}

func anyColumnCycle(segments []RoutingSegment) bool {
	for k := range segments {
		if len(segments[k].Edges) > 0 && columnCycle(segments, k) {
			return true
		}
	}
	return false
}

func jogRoutingGap(r *Routing, gap *RoutingGap) {
	segments := gap.Segments
	if !anyColumnCycle(segments) {
		return
	}
	sources := make([]int32, len(segments))
	order := make([]int, 0, len(segments))
	for k, s := range segments {
		sources[k] = s.SourceX
		if len(s.Edges) > 0 {
			order = append(order, k)
		}
	}
	slices.SortFunc(order, func(a, b int) int {
		return cmp.Or(segmentOrder(segments[b], segments[a]), cmp.Compare(b, a))
	})
	for _, k := range order {
		if !columnCycle(segments, k) {
			continue
		}
		c, ok := jogColumn(sources, segments, k)
		if !ok {
			continue
		}
		segments[k].SourceX = c
		for _, e := range segments[k].Edges {
			setSourceRun(r, int(e), c)
		}
	}
}

func Route(p *Proper, layers [][]int32, x []int32) (*Routing, error) {
	if _, err := coordinateLayers(p, layers); err != nil {
		return nil, err
	}
	if len(x) != len(p.Nodes) {
		return nil, ErrGraph
	}
	if _, err := coordinateParams(p); err != nil {
		return nil, err
	}
	r := &Routing{Gaps: make([]RoutingGap, max(0, len(layers)-1)), SourceX: make([]int32, len(p.Edges)), TargetX: make([]int32, len(p.Edges)), Segment: make([]int32, len(p.Edges))}
	if err := routingPorts(p, x, r); err != nil {
		return nil, err
	}
	if err := groupProxyPorts(p, x, r); err != nil {
		return nil, err
	}
	for i := range p.Edges {
		if !drawChain(p, p.Edges[i]) {
			continue
		}
		addRoutingSegment(p, r, i)
	}
	if err := reversedRuns(p, x, r); err != nil {
		return nil, err
	}
	for i := range r.Gaps {
		jogRoutingGap(r, &r.Gaps[i])
		numberRoutingGap(&r.Gaps[i])
	}
	return r, nil
}

func (g routeGeometry) chainPoints(e ProperEdge, i int, slot int32) ([]geom.Point, error) {
	p, r, y, top, h := g.p, g.r, g.y, g.top, g.heights
	a := geom.Point{X: r.SourceX[i], Y: y[e.Tail]}
	n := int64(a.Y) + int64(p.Nodes[e.Tail].H)
	snapped := sourceTopProxy(p, e)
	if snapped {
		n = int64(top[p.Rank[e.Tail]])
	}
	if n > math.MaxInt32 {
		return nil, geom.ErrOverflow
	}
	a.Y = int32(n)
	b := geom.Point{X: r.TargetX[i], Y: y[e.Head]}
	var run int32
	if snapped {
		run = r.sourceRun(i)
	} else {
		run = gutterRun(p, r, e.Tail, int32(i))
	}
	points := appendRoutePoints(nil, []geom.Point{a, {X: run, Y: a.Y}})
	if run == b.X {
		return appendRoutePoints(points, []geom.Point{b}), nil
	}
	rank := p.Rank[e.Tail]
	s := r.Gaps[rank].Segments[r.Segment[i]]
	mid := int64(top[rank]) + int64(h[rank]) + int64(slot)*(int64(s.Slot)+1) + int64(slot)/2
	if mid > math.MaxInt32 {
		return nil, geom.ErrOverflow
	}
	return appendRoutePoints(points, []geom.Point{{X: run, Y: int32(mid)}, {X: b.X, Y: int32(mid)}, b}), nil
}

func RoutePoints(p *Proper, layers [][]int32, x, y, rankTop []int32, r *Routing) ([]EdgeRoute, []Box, error) {
	geometry := routeGeometry{p: p, r: r, x: x, y: y, top: rankTop, layers: layers}
	if err := geometry.prepare(); err != nil {
		return nil, nil, err
	}
	return geometry.points()
}

func (g *routeGeometry) prepare() error {
	if _, err := coordinateLayers(g.p, g.layers); err != nil {
		return err
	}
	if len(g.x) != len(g.p.Nodes) || len(g.y) != len(g.p.Nodes) || len(g.top) != len(g.layers) || g.r == nil {
		return ErrGraph
	}
	params, err := coordinateParams(g.p)
	if err != nil {
		return err
	}
	g.slot = params.Slot
	g.heights = rankHeights(g.p, g.layers)
	return nil
}

func (g routeGeometry) points() ([]EdgeRoute, []Box, error) {
	routes, err := g.chains()
	if err != nil {
		return nil, nil, err
	}
	labels, err := placedLabels(g.p, g.x, g.y)
	if err != nil {
		return nil, nil, err
	}
	if err := g.reversedPoints(routes, &labels); err != nil {
		return nil, nil, err
	}
	g.r.LabelReservations = labels.reservations
	return routes, labels.boxes, nil
}

func (g routeGeometry) chains() ([]EdgeRoute, error) {
	routes := make([]EdgeRoute, len(g.p.Chains))
	for i := range routes {
		routes[i].Original = int32(i)
	}
	for i, e := range g.p.Edges {
		if !drawChain(g.p, e) {
			continue
		}
		points, err := g.chainPoints(e, i, g.slot)
		if err != nil {
			return nil, err
		}
		routes[e.Original].Points = appendRoutePoints(routes[e.Original].Points, points)
	}
	return routes, nil
}

func appendRoutePoints(out, points []geom.Point) []geom.Point {
	for _, point := range points {
		if len(out) == 0 || out[len(out)-1] != point {
			out = append(out, point)
		}
	}
	return out
}

func (r *Routing) sourceRun(index int) int32 {
	if len(r.SourceRunX) > 0 {
		return r.SourceRunX[index]
	}
	return r.SourceX[index]
}

func sizeProperPorts(g *Graph, p *Proper) error {
	for i, node := range g.Nodes {
		if node.Border != BorderNone || node.Role == scene.RoleGroup || node.Exact {
			continue
		}
		count := max(properNeighbourCount(p, int32(i), p.In[i]), properNeighbourCount(p, int32(i), p.Out[i]))
		width, err := coordinate((int64(count) + 1) * int64(g.PortGap))
		if err != nil {
			return err
		}
		g.Nodes[i].W = max(g.Nodes[i].W, width)
		p.Nodes[i].W = g.Nodes[i].W
	}
	return nil
}

func properNeighbourCount(p *Proper, node int32, edges []int32) int {
	neighbours := make(map[int32]struct{}, len(edges))
	for _, index := range edges {
		edge := p.Edges[index]
		if edge.Original < 0 {
			continue
		}
		neighbour := edge.Tail
		if neighbour == node {
			neighbour = edge.Head
		}
		neighbours[neighbour] = struct{}{}
	}
	return len(neighbours)
}
