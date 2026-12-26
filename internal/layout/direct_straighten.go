package layout

import (
	"slices"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

func isLayeredKind(kind string) bool {
	switch kind {
	case "flowchart", "class", "requirement", "er", "c4", "usecase", "agentflow", "swimlane", "state":
		return true
	default:
		return false
	}
}

func isRectNodeShape(in Input, id string) bool {
	for i := range in.Boxes {
		if in.Boxes[i].ID == id && in.Boxes[i].Role == scene.RoleNode {
			switch in.Boxes[i].Shape {
			case "", "rect", "squareRect", "roundedRect", "rounded":
				return true
			}
			return false
		}
	}
	return false
}

func simplifyOrtho(raw []geom.Point) []geom.Point {
	var out []geom.Point
	for _, p := range raw {
		if len(out) > 0 && out[len(out)-1] == p {
			continue
		}
		for len(out) >= 2 && orthoMonotoneCollinear(out[len(out)-2], out[len(out)-1], p) {
			out = out[:len(out)-1]
		}
		out = append(out, p)
	}
	return out
}

func orthoMonotoneCollinear(a, b, c geom.Point) bool {
	if a.X == b.X && b.X == c.X {
		return monotoneBetween(a.Y, b.Y, c.Y)
	}
	if a.Y == b.Y && b.Y == c.Y {
		return monotoneBetween(a.X, b.X, c.X)
	}
	return false
}

func monotoneBetween(a, b, c int32) bool {
	return (a <= b && b <= c) || (a >= b && b >= c)
}

func isOrthoPolyline(pts []geom.Point) bool {
	if len(pts) < 2 {
		return false
	}
	for i := 1; i < len(pts); i++ {
		a, b := pts[i-1], pts[i]
		if a == b || (a.X != b.X && a.Y != b.Y) {
			return false
		}
	}
	return true
}

func countOrthoBends(pts []geom.Point) int {
	var dedup []geom.Point
	for _, p := range pts {
		if len(dedup) == 0 || dedup[len(dedup)-1] != p {
			dedup = append(dedup, p)
		}
	}
	bends := 0
	for i := 2; i < len(dedup); i++ {
		a, b, c := dedup[i-2], dedup[i-1], dedup[i]
		ux, uy := int64(b.X)-int64(a.X), int64(b.Y)-int64(a.Y)
		vx, vy := int64(c.X)-int64(b.X), int64(c.Y)-int64(b.Y)
		if ux*vy-uy*vx != 0 || ux*vx+uy*vy < 0 {
			bends++
		}
	}
	return bends
}

func manhattanLen(pts []geom.Point) int64 {
	var total int64
	for i := 1; i < len(pts); i++ {
		total += abs64(int64(pts[i].X)-int64(pts[i-1].X)) + abs64(int64(pts[i].Y)-int64(pts[i-1].Y))
	}
	return total
}

func onBoxBoundary(p geom.Point, r geom.Rect) bool {
	rx, ry, rw, rh := int64(r.X), int64(r.Y), int64(r.W), int64(r.H)
	px, py := int64(p.X), int64(p.Y)
	return rx <= px && px <= rx+rw && ry <= py && py <= ry+rh &&
		(px == rx || px == rx+rw || py == ry || py == ry+rh)
}

func dumpAncestors(boxes []scene.Box, id string) []string {
	var out []string
	cur := id
	for range len(boxes) {
		found := -1
		for i := range boxes {
			if boxes[i].ID == cur {
				found = i
				break
			}
		}
		if found < 0 || boxes[found].Parent == "" {
			break
		}
		cur = boxes[found].Parent
		out = append(out, cur)
	}
	return out
}

func inRouteScope(boxes []scene.Box, fromID, toID, boxID string) bool {
	if boxID == fromID || boxID == toID {
		return true
	}
	if slices.Contains(dumpAncestors(boxes, fromID), boxID) {
		return true
	}
	return slices.Contains(dumpAncestors(boxes, toID), boxID)
}

func inflateRect64(r geom.Rect, pad int64) (geom.Rect, bool) {
	x := int64(r.X) - pad
	y := int64(r.Y) - pad
	w := int64(r.W) + 2*pad
	h := int64(r.H) + 2*pad
	if w < 0 || h < 0 || abs64(x) > geom.CoordLimit || abs64(y) > geom.CoordLimit ||
		abs64(x+w) > geom.CoordLimit || abs64(y+h) > geom.CoordLimit {
		return geom.Rect{}, false
	}
	return geom.Rect{X: int32(x), Y: int32(y), W: int32(w), H: int32(h)}, true
}

func polylineHitsRectOpen(pts []geom.Point, r geom.Rect) bool {
	hit, err := geom.PolylineHitsRect(pts, r)
	return err != nil || hit
}

func minSegRectGap(pts []geom.Point, r geom.Rect) int64 {
	best := int64(geom.CoordLimit)
	rx0, ry0 := int64(r.X), int64(r.Y)
	rx1, ry1 := rx0+int64(r.W), ry0+int64(r.H)
	for i := 1; i < len(pts); i++ {
		a, b := pts[i-1], pts[i]
		if a == b {
			continue
		}
		ax0, ax1 := min(int64(a.X), int64(b.X)), max(int64(a.X), int64(b.X))
		ay0, ay1 := min(int64(a.Y), int64(b.Y)), max(int64(a.Y), int64(b.Y))
		g := max(int64(0), ax0-rx1, rx0-ax1, ay0-ry1, ry0-ay1)
		if g < best {
			best = g
		}
	}
	return best
}

func segsCollinearOverlap(a1, a2, b1, b2 geom.Point) bool {
	if a1.Y == a2.Y && b1.Y == b2.Y && a1.Y == b1.Y {
		lo := max(min(int64(a1.X), int64(a2.X)), min(int64(b1.X), int64(b2.X)))
		hi := min(max(int64(a1.X), int64(a2.X)), max(int64(b1.X), int64(b2.X)))
		return lo < hi
	}
	if a1.X == a2.X && b1.X == b2.X && a1.X == b1.X {
		lo := max(min(int64(a1.Y), int64(a2.Y)), min(int64(b1.Y), int64(b2.Y)))
		hi := min(max(int64(a1.Y), int64(a2.Y)), max(int64(b1.Y), int64(b2.Y)))
		return lo < hi
	}
	return false
}

func polylinesCollinearOverlap(p, q []geom.Point) bool {
	for i := 1; i < len(p); i++ {
		if p[i-1] == p[i] {
			continue
		}
		for j := 1; j < len(q); j++ {
			if q[j-1] == q[j] {
				continue
			}
			if segsCollinearOverlap(p[i-1], p[i], q[j-1], q[j]) {
				return true
			}
		}
	}
	return false
}

func segProperCross(a1, a2, b1, b2 geom.Point) bool {
	orient := func(p, q, r geom.Point) int64 {
		v := (int64(q.X)-int64(p.X))*(int64(r.Y)-int64(p.Y)) - (int64(q.Y)-int64(p.Y))*(int64(r.X)-int64(p.X))
		if v < 0 {
			return -1
		}
		if v > 0 {
			return 1
		}
		return 0
	}
	return orient(a1, a2, b1)*orient(a1, a2, b2) == -1 && orient(b1, b2, a1)*orient(b1, b2, a2) == -1
}

func polylineCrossCount(p, q []geom.Point) int64 {
	var n int64
	for i := 1; i < len(p); i++ {
		if p[i-1] == p[i] {
			continue
		}
		for j := 1; j < len(q); j++ {
			if q[j-1] == q[j] {
				continue
			}
			if segProperCross(p[i-1], p[i], q[j-1], q[j]) {
				n++
			}
		}
	}
	return n
}

func crossingsAgainstScene(routes []scene.Route, idx int, pts []geom.Point) int64 {
	var total int64
	for j := range routes {
		if j == idx {
			continue
		}
		total += polylineCrossCount(pts, routes[j].Points)
	}
	return total
}

func straightenVectorJogs(in Input, s *scene.Scene) {
	if in.Profile != scene.ProfileVector || !isLayeredKind(in.Kind) {
		return
	}
	const gap = int64(256)
	for idx := range s.Routes {
		r := &s.Routes[idx]
		if !r.Orthogonal || r.From == r.To || len(r.Points) < 4 || !edgeWireMatchesDump(s, r) {
			continue
		}
		origBends := countOrthoBends(r.Points)
		if origBends == 0 {
			continue
		}
		cur := simplifyOrtho(r.Points)
		cur = collapseInteriorUJogs(in, s, idx, cur, gap)
		cur = slideRectStartStub(in, s, idx, cur, gap)
		cur = slideRectEndStub(in, s, idx, cur, gap)
		if countOrthoBends(cur) < origBends {
			previous := r.Points
			r.Points = cur
			retargetEdgeItems(s, r.ID, previous, cur)
		}
	}
}

func edgeWireMatchesDump(s *scene.Scene, r *scene.Route) bool {
	if len(r.Points) < 2 {
		return false
	}
	for _, group := range s.Groups {
		if group.Role != scene.GroupRoleEdge || group.Owner != r.ID {
			continue
		}
		for _, item := range group.Items {
			if line, ok := item.(*scene.Polyline); ok && line.Style == "edge" {
				return len(line.Points) >= 2 &&
					line.Points[0] == r.Points[0] &&
					line.Points[len(line.Points)-1] == r.Points[len(r.Points)-1]
			}
		}
	}
	return true
}

func collapseInteriorUJogs(in Input, s *scene.Scene, idx int, cur []geom.Point, gap int64) []geom.Point {
	for range len(cur) + 1 {
		next, changed := collapseOneUJog(in, s, idx, cur, gap)
		if !changed {
			return cur
		}
		cur = next
	}
	return cur
}

func collapseOneUJog(in Input, s *scene.Scene, idx int, cur []geom.Point, gap int64) ([]geom.Point, bool) {
	for k := 0; k+5 < len(cur); k++ {
		for _, cand := range ujogCandidates(in, s, idx, cur, k) {
			if jogCandidateOK(s, idx, cur, cand, gap) {
				return cand, true
			}
		}
	}
	return cur, false
}

func ujogCandidates(in Input, s *scene.Scene, idx int, cur []geom.Point, k int) [][]geom.Point {
	var cands [][]geom.Point
	if cand, ok := ujogCrossCandidate(cur, k); ok {
		cands = append(cands, cand)
	}
	if cand, ok := ujogBypassCandidate(in, s, idx, cur, k); ok {
		cands = append(cands, cand)
	}
	return cands
}

func ujogCrossCandidate(cur []geom.Point, k int) ([]geom.Point, bool) {
	if k < 1 || k+5 >= len(cur)-1 {
		return nil, false
	}
	p0, p1, p2, p3, p4, p5 := cur[k], cur[k+1], cur[k+2], cur[k+3], cur[k+4], cur[k+5]
	if horizontalUJog(p0, p1, p2, p3, p4, p5) && p1.Y == p4.Y {
		return replaceUJog(cur, k, geom.Point{X: p0.X, Y: p2.Y}, geom.Point{X: p5.X, Y: p2.Y}), true
	}
	if verticalUJog(p0, p1, p2, p3, p4, p5) && p1.X == p4.X {
		return replaceUJog(cur, k, geom.Point{X: p2.X, Y: p0.Y}, geom.Point{X: p2.X, Y: p5.Y}), true
	}
	return nil, false
}

func ujogBypassCandidate(in Input, s *scene.Scene, idx int, cur []geom.Point, k int) ([]geom.Point, bool) {
	headOK := k > 0 || isRectNodeShape(in, s.Routes[idx].From)
	tailOK := k+5 < len(cur)-1 || isRectNodeShape(in, s.Routes[idx].To)
	if !headOK || !tailOK {
		return nil, false
	}
	p0, p1, p2, p3, p4, p5 := cur[k], cur[k+1], cur[k+2], cur[k+3], cur[k+4], cur[k+5]
	closed := horizontalUJog(p0, p1, p2, p3, p4, p5) && p0.Y == p5.Y
	closed = closed || verticalUJog(p0, p1, p2, p3, p4, p5) && p0.X == p5.X
	if !closed {
		return nil, false
	}
	return replaceUJog(cur, k, p0, p5), true
}

func horizontalUJog(p0, p1, p2, p3, p4, p5 geom.Point) bool {
	return p0.Y == p1.Y && p1.X == p2.X && p2.Y == p3.Y && p3.X == p4.X && p4.Y == p5.Y
}

func verticalUJog(p0, p1, p2, p3, p4, p5 geom.Point) bool {
	return p0.X == p1.X && p1.Y == p2.Y && p2.X == p3.X && p3.Y == p4.Y && p4.X == p5.X
}

func replaceUJog(cur []geom.Point, k int, points ...geom.Point) []geom.Point {
	next := slices.Clone(cur[:k])
	next = append(next, points...)
	next = append(next, cur[k+6:]...)
	return simplifyOrtho(next)
}

func endpointFree(routes []scene.Route, idx int, pt geom.Point) bool {
	for j := range routes {
		if j == idx || len(routes[j].Points) == 0 {
			continue
		}
		ps := routes[j].Points
		if ps[0] == pt || ps[len(ps)-1] == pt {
			return false
		}
	}
	return true
}

func slideRectStartStub(in Input, s *scene.Scene, idx int, cur []geom.Point, gap int64) []geom.Point {
	if len(cur) < 4 || !isRectNodeShape(in, s.Routes[idx].From) {
		return cur
	}
	bi := sceneBoxIndex(s, s.Routes[idx].From)
	if bi < 0 || s.Boxes[bi].Role != scene.RoleNode {
		return cur
	}
	fb := s.Boxes[bi].Rect
	head, ok := rectSlidePoint(cur[0], cur[1], cur[2], fb, gap)
	if !ok || !endpointFree(s.Routes, idx, head) {
		return cur
	}
	cand := simplifyOrtho(append([]geom.Point{head}, cur[2:]...))
	if jogCandidateOK(s, idx, cur, cand, gap) {
		return cand
	}
	return cur
}

func slideRectEndStub(in Input, s *scene.Scene, idx int, cur []geom.Point, gap int64) []geom.Point {
	if len(cur) < 4 || !isRectNodeShape(in, s.Routes[idx].To) {
		return cur
	}
	bi := sceneBoxIndex(s, s.Routes[idx].To)
	if bi < 0 || s.Boxes[bi].Role != scene.RoleNode {
		return cur
	}
	tb := s.Boxes[bi].Rect
	m := len(cur)
	tail, ok := rectSlidePoint(cur[m-1], cur[m-2], cur[m-3], tb, gap)
	if !ok || !endpointFree(s.Routes, idx, tail) {
		return cur
	}
	next := slices.Clone(cur[:m-2])
	next = append(next, tail)
	cand := simplifyOrtho(next)
	if jogCandidateOK(s, idx, cur, cand, gap) {
		return cand
	}
	return cur
}

func rectSlidePoint(endpoint, elbow, inner geom.Point, side geom.Rect, gap int64) (geom.Point, bool) {
	if point, ok := horizontalRectSlide(endpoint, elbow, inner, side, gap); ok {
		return point, true
	}
	return verticalRectSlide(endpoint, elbow, inner, side, gap)
}

func horizontalRectSlide(endpoint, elbow, inner geom.Point, side geom.Rect, gap int64) (geom.Point, bool) {
	if endpoint.Y != elbow.Y || elbow.X != inner.X || (endpoint.X != side.X && endpoint.X != side.X+side.W) {
		return geom.Point{}, false
	}
	if int64(side.Y)+gap > int64(inner.Y) || int64(inner.Y) > int64(side.Y)+int64(side.H)-gap {
		return geom.Point{}, false
	}
	return geom.Point{X: endpoint.X, Y: inner.Y}, true
}

func verticalRectSlide(endpoint, elbow, inner geom.Point, side geom.Rect, gap int64) (geom.Point, bool) {
	if endpoint.X != elbow.X || elbow.Y != inner.Y || (endpoint.Y != side.Y && endpoint.Y != side.Y+side.H) {
		return geom.Point{}, false
	}
	if int64(side.X)+gap > int64(inner.X) || int64(inner.X) > int64(side.X)+int64(side.W)-gap {
		return geom.Point{}, false
	}
	return geom.Point{X: inner.X, Y: endpoint.Y}, true
}

func pointsBounded(pts []geom.Point) bool {
	for _, p := range pts {
		if abs64(int64(p.X)) > geom.CoordLimit || abs64(int64(p.Y)) > geom.CoordLimit {
			return false
		}
	}
	return true
}

func jogCandidateOK(s *scene.Scene, idx int, oldPts, candPts []geom.Point, gap int64) bool {
	if !jogShapeImproves(oldPts, candPts) {
		return false
	}
	r := &s.Routes[idx]
	if !jogEndpointsClear(s, r, candPts) {
		return false
	}
	if !jogObstaclesClear(s, r, oldPts, candPts, gap) {
		return false
	}
	return jogRoutesClear(s, idx, oldPts, candPts) && crossingsAgainstScene(s.Routes, idx, candPts) <= crossingsAgainstScene(s.Routes, idx, oldPts)
}

func jogShapeImproves(oldPts, candPts []geom.Point) bool {
	if !isOrthoPolyline(candPts) || !pointsBounded(candPts) {
		return false
	}
	return countOrthoBends(candPts) < countOrthoBends(oldPts) && manhattanLen(candPts) <= manhattanLen(oldPts)
}

func jogEndpointsClear(s *scene.Scene, r *scene.Route, candPts []geom.Point) bool {
	fi, ti := sceneBoxIndex(s, r.From), sceneBoxIndex(s, r.To)
	if fi < 0 || ti < 0 {
		return false
	}
	if !onBoxBoundary(candPts[0], s.Boxes[fi].Rect) || !onBoxBoundary(candPts[len(candPts)-1], s.Boxes[ti].Rect) {
		return false
	}
	fromBlocked := s.Boxes[fi].Exclusive && polylineHitsRectOpen(candPts, s.Boxes[fi].Rect)
	toBlocked := s.Boxes[ti].Exclusive && polylineHitsRectOpen(candPts, s.Boxes[ti].Rect)
	return !fromBlocked && !toBlocked
}

func jogObstaclesClear(s *scene.Scene, r *scene.Route, oldPts, candPts []geom.Point, gap int64) bool {
	if !jogBoxesClear(s, r, candPts, gap) {
		return false
	}
	if !jogGroupTextClear(s, candPts, gap) {
		return false
	}
	return jogLabelsClear(s, r, oldPts, candPts, gap)
}

func jogBoxesClear(s *scene.Scene, r *scene.Route, candPts []geom.Point, gap int64) bool {
	for i := range s.Boxes {
		if !jogBoxClear(s, r, &s.Boxes[i], candPts, gap) {
			return false
		}
	}
	return true
}

func jogBoxClear(s *scene.Scene, r *scene.Route, b *scene.Box, candPts []geom.Point, gap int64) bool {
	if b.ID == r.From || b.ID == r.To {
		return true
	}
	inScope := inRouteScope(s.Boxes, r.From, r.To, b.ID)
	if b.Exclusive && !inScope {
		padded, ok := inflateRect64(b.Rect, gap)
		return ok && !polylineHitsRectOpen(candPts, padded)
	}
	return b.Role != scene.RoleGroup || b.Exclusive || inScope || !polylineHitsRectOpen(candPts, b.Rect)
}

func jogGroupTextClear(s *scene.Scene, candPts []geom.Point, gap int64) bool {
	for _, group := range s.Groups {
		if group.Role != scene.GroupRoleGroup {
			continue
		}
		for _, item := range group.Items {
			text, ok := item.(*scene.Text)
			if !ok || text.Rect.W <= 0 || text.Rect.H <= 0 {
				continue
			}
			padded, valid := inflateRect64(text.Rect, gap)
			if !valid || polylineHitsRectOpen(candPts, padded) {
				return false
			}
		}
	}
	return true
}

func jogLabelsClear(s *scene.Scene, r *scene.Route, oldPts, candPts []geom.Point, gap int64) bool {
	if !paddedLabelsClear(s, candPts, gap) {
		return false
	}
	for i := range s.Labels {
		l := &s.Labels[i]
		if l.Rect.W <= 0 || l.Rect.H <= 0 {
			continue
		}
		if l.Owner == r.ID && minSegRectGap(candPts, l.Rect) > max(gap, minSegRectGap(oldPts, l.Rect)) {
			return false
		}
	}
	return true
}

func paddedLabelsClear(s *scene.Scene, pts []geom.Point, gap int64) bool {
	for i := range s.Labels {
		l := &s.Labels[i]
		if l.Rect.W <= 0 || l.Rect.H <= 0 {
			continue
		}
		padded, ok := inflateRect64(l.Rect, gap)
		if !ok || polylineHitsRectOpen(pts, padded) {
			return false
		}
	}
	return true
}

func jogRoutesClear(s *scene.Scene, idx int, oldPts, candPts []geom.Point) bool {
	for j := range s.Routes {
		if j == idx {
			continue
		}
		if polylinesCollinearOverlap(candPts, s.Routes[j].Points) && !polylinesCollinearOverlap(oldPts, s.Routes[j].Points) {
			return false
		}
	}
	return true
}
