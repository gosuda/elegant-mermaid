package layout

import (
	"slices"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

type directSpan struct{ x0, y0, x1, y1 int64 }

func occupied(r geom.Rect) directSpan {
	x, y := int64(r.X), int64(r.Y)
	return directSpan{x, y, x + int64(r.W), y + int64(r.H)}
}

func pathSpan(points []geom.Point) directSpan {
	x, y := int64(points[0].X), int64(points[0].Y)
	b := directSpan{x, y, x, y}
	for _, p := range points[1:] {
		b.x0, b.y0 = min(b.x0, int64(p.X)), min(b.y0, int64(p.Y))
		b.x1, b.y1 = max(b.x1, int64(p.X)), max(b.y1, int64(p.Y))
	}
	return b
}

func (b directSpan) near(other directSpan, gap int64) bool {
	return b.x0 < other.x1+gap && other.x0 < b.x1+gap &&
		b.y0 < other.y1+gap && other.y0 < b.y1+gap
}

func (b directSpan) contains(other directSpan) bool {
	return b.x0 <= other.x0 && b.y0 <= other.y0 && other.x1 <= b.x1 && other.y1 <= b.y1
}

func (b directSpan) faces(line directSpan) bool {
	if line.x0 == line.x1 {
		return b.x0 < line.x0 && line.x0 < b.x1 && (b.y1 == line.y0 || b.y0 == line.y1)
	}
	return b.y0 < line.y0 && line.y0 < b.y1 && (b.x1 == line.x0 || b.x0 == line.x1)
}

type clearChannel struct {
	scene     *scene.Scene
	boxes     map[string]directSpan
	paths     []directSpan
	gap       int64
	portGap   int64
	edgeStart int
}

func preferDirect(in Input, s *scene.Scene) {
	switch in.Kind {
	case "sequence", "gitgraph", "railroad", "treeview", "timeline":
		return
	}
	if !slices.ContainsFunc(s.Routes, routedCorner) {
		straightenVectorJogs(in, s)
		return
	}
	c := clearChannel{scene: s, boxes: make(map[string]directSpan, len(s.Boxes)), gap: 1, portGap: 1}
	if in.Profile == scene.ProfileVector {
		c.gap, c.portGap = 4*64, 8*64
	}
	for _, b := range s.Boxes {
		if b.Role == scene.RoleNode {
			c.boxes[b.ID] = occupied(b.Rect)
		}
	}
	c.paths = make([]directSpan, len(s.Routes))
	for i, r := range s.Routes {
		if len(r.Points) != 0 {
			c.paths[i] = pathSpan(r.Points)
		}
	}
	c.edgeStart = slices.IndexFunc(s.Groups, func(g *scene.Group) bool { return g.Role == scene.GroupRoleEdge })
	c.exchange(in)
	for i := range s.Routes {
		c.shorten(i)
	}
	straightenVectorJogs(in, s)
}

func routedCorner(r scene.Route) bool {
	if !r.Orthogonal || r.From == r.To || len(r.Points) < 3 {
		return false
	}
	p, q := r.Points[0], r.Points[len(r.Points)-1]
	if (p.X == q.X) == (p.Y == q.Y) {
		return false
	}
	if p.X == q.X {
		return slices.ContainsFunc(r.Points, func(a geom.Point) bool { return a.X != p.X })
	}
	return slices.ContainsFunc(r.Points, func(a geom.Point) bool { return a.Y != p.Y })
}

func (c *clearChannel) shorten(i int) {
	r := &c.scene.Routes[i]
	if !routedCorner(*r) {
		return
	}
	line := [2]geom.Point{r.Points[0], r.Points[len(r.Points)-1]}
	span := pathSpan(line[:])
	if !c.boxes[r.From].faces(span) || !c.boxes[r.To].faces(span) || !c.clear(span, i, i) {
		return
	}
	c.installLine(i, line)
}

func (c *clearChannel) clearsBoxes(span directSpan, r *scene.Route) bool {
	s := c.scene
	for _, b := range s.Boxes {
		if b.ID == r.From || b.ID == r.To {
			continue
		}
		other := occupied(b.Rect)
		if b.Role == scene.RoleGroup && !b.Exclusive && (s.Kind == "architecture" || other.contains(c.boxes[r.From]) && other.contains(c.boxes[r.To])) {
			continue
		}
		if span.near(other, c.gap) {
			return false
		}
	}
	return true
}

func (c *clearChannel) clearsLabels(span directSpan, owner, peer string) bool {
	for _, l := range c.scene.Labels {
		if l.Rect.W > 0 && l.Rect.H > 0 && (l.Owner == owner || l.Owner == peer || span.near(occupied(l.Rect), c.portGap)) {
			return false
		}
	}
	return true
}

func (c *clearChannel) clear(span directSpan, i, j int) bool {
	s := c.scene
	r := &s.Routes[i]
	if !c.clearsBoxes(span, r) {
		return false
	}
	if !c.clearsLabels(span, r.ID, s.Routes[j].ID) {
		return false
	}
	for k, path := range c.paths {
		if k != i && k != j && span.near(path, c.portGap) {
			return false
		}
	}
	return s.Kind != "architecture" || c.clearsHeadings(span)
}

func (c *clearChannel) clearsHeadings(span directSpan) bool {
	for _, group := range c.scene.Groups {
		if group.Role != scene.GroupRoleGroup {
			continue
		}
		for _, item := range group.Items {
			if text, ok := item.(*scene.Text); ok && span.near(occupied(text.Rect), c.gap) {
				return false
			}
		}
	}
	return true
}

func (c *clearChannel) installLine(i int, line [2]geom.Point) {
	r, g := &c.scene.Routes[i], c.scene.Groups[c.edgeStart+i]
	previous := [2]geom.Point{r.Points[0], r.Points[len(r.Points)-1]}
	for _, item := range g.Items {
		switch v := item.(type) {
		case *scene.Polyline:
			if v.Style != "edge" {
				continue
			}
			painted := line
			if c.scene.Options.Profile == scene.ProfileVector && previous == line {
				painted = [2]geom.Point{v.Points[0], v.Points[len(v.Points)-1]}
			}
			v.Points = append(v.Points[:0], painted[:]...)
		case *scene.MarkerRef:
			retargetMarker(v, previous[:], line[:])
		}
	}
	r.Points = append(r.Points[:0], line[:]...)
}

type incident struct {
	edges [2]int
	count int
}

func exchangeEnds(boxes []Box, routes []scene.Route) map[string]incident {
	ends := make(map[string]incident, len(boxes))
	for _, b := range boxes {
		switch b.Shape {
		case "", "rect", "squareRect", "roundedRect", "rounded":
			ends[b.ID] = incident{}
		}
	}
	for i, r := range routes {
		for _, id := range [...]string{r.From, r.To} {
			list, ok := ends[id]
			if !ok {
				continue
			}
			if list.count < len(list.edges) {
				list.edges[list.count] = i
			}
			list.count++
			ends[id] = list
		}
	}
	return ends
}

func (c *clearChannel) exchange(in Input) {
	switch in.Kind {
	case "flowchart", "state", "class", "requirement", "agentflow", "swimlane":
	default:
		return
	}
	s := c.scene
	ends := exchangeEnds(in.Boxes, s.Routes)
	for i, r := range s.Routes {
		pair := ends[r.From]
		if pair.count == len(pair.edges) && pair.edges[0] == i && pair == ends[r.To] {
			c.pair(i, pair.edges[1])
		}
	}
}

func exchangePair(a, b *scene.Route) bool {
	return a.From == b.To && a.To == b.From && a.Orthogonal && b.Orthogonal &&
		len(a.Points) >= 2 && len(b.Points) >= 2 && (routedCorner(*a) || routedCorner(*b))
}

func (c *clearChannel) pair(i, j int) {
	s := c.scene
	a, b := &s.Routes[i], &s.Routes[j]
	if !exchangePair(a, b) {
		return
	}
	p, q := a.Points[0], a.Points[len(a.Points)-1]
	if b.Points[0] != q || b.Points[len(b.Points)-1] != p {
		return
	}
	from, to := c.boxes[a.From], c.boxes[a.To]
	span := pathSpan([]geom.Point{p, q})
	if !from.faces(span) || !to.faces(span) {
		return
	}
	left, right, ok := c.parallelLines(p, q, from, to)
	if !ok {
		return
	}
	if !c.clear(pathSpan([]geom.Point{left[0], right[0]}), i, j) {
		return
	}
	c.installLine(i, left)
	c.installLine(j, right)
}

func (c *clearChannel) parallelLines(p, q geom.Point, from, to directSpan) ([2]geom.Point, [2]geom.Point, bool) {
	left, right := [2]geom.Point{p, q}, [2]geom.Point{q, p}
	axis := laneAxisX
	if p.Y == q.Y {
		axis = laneAxisY
	}
	if !c.centered(axis, from, p) || !c.centered(axis, to, q) {
		return left, right, false
	}
	offset := int32(c.gap)
	if p.Y > q.Y || p.X > q.X {
		offset = -offset
	}
	for k := range left {
		*axis.point(&left[k]) -= offset
		*axis.point(&right[k]) += offset
	}
	return left, right, true
}

func (c *clearChannel) centered(axis laneAxis, box directSpan, p geom.Point) bool {
	lo, hi := box.x0, box.x1
	if axis == laneAxisY {
		lo, hi = box.y0, box.y1
	}
	center := int64(*axis.point(&p))
	return center == lo+(hi-lo)/2 && lo+c.gap < center && center+c.gap < hi
}
