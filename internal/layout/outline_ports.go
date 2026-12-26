package layout

import (
	"math/bits"
	"slices"
	"strings"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

type portKind uint8

const (
	portNone portKind = iota
	portDiamond
	portEllipse
	portCylinder
	portStadium
	portHexagon
	portLeanRight
	portLeanLeft
	portTrapBottom
	portTrapTop
	portOdd
	portDocument
)

type portOutline struct {
	box  geom.Rect
	kind portKind
}

var portKinds = map[string]portKind{
	"choice": portDiamond, "diamond": portDiamond, "diam": portDiamond, "bpmn-gateway": portDiamond,
	"sm-circ": portEllipse, "fr-circ": portEllipse, "usecaseEllipse": portEllipse, "usecaseBusiness": portEllipse,
	"circle": portEllipse, "f-circ": portEllipse, "cross-circ": portEllipse, "iconCircle": portEllipse,
	"doublecircle": portEllipse, "dbl-circ": portEllipse, "bpmn-start": portEllipse, "bpmn-end": portEllipse,
	"bpmn-intermediate": portEllipse, "bpmn-boundary": portEllipse, "ellipse": portEllipse,
	"cylinder": portCylinder, "cyl": portCylinder, "h-cyl": portCylinder, "lin-cyl": portCylinder, "bpmn-data-store": portCylinder,
	"stadium": portStadium,
	"hexagon": portHexagon, "hex": portHexagon,
	"lean_right": portLeanRight, "lean-r": portLeanRight,
	"lean_left": portLeanLeft, "lean-l": portLeanLeft,
	"trapezoid": portTrapBottom, "trap-b": portTrapBottom,
	"inv_trapezoid": portTrapTop, "trap-t": portTrapTop,
	"odd": portOdd,
	"doc": portDocument, "lin-doc": portDocument,
}

func portKindOf(raw string) portKind {
	shape, _, _ := strings.Cut(raw, ":")
	return portKinds[shape]
}

func outlinePorts(in Input, s *scene.Scene) error {
	if in.Profile != scene.ProfileVector {
		return nil
	}
	outlines := make(map[string]portOutline)
	for i, node := range in.Boxes {
		if node.Role != scene.RoleNode {
			continue
		}
		if kind := portKindOf(node.Shape); kind != portNone {
			outlines[node.ID] = portOutline{box: s.Boxes[i].Rect, kind: kind}
		}
	}
	if len(outlines) == 0 {
		return nil
	}
	edge := 0
	for _, group := range s.Groups {
		if group.Role != scene.GroupRoleEdge {
			continue
		}
		if err := attachOutline(group, &s.Routes[edge], outlines); err != nil {
			return err
		}
		edge++
	}
	return nil
}

func attachOutline(group *scene.Group, route *scene.Route, outlines map[string]portOutline) error {
	points := route.Points
	last := len(points) - 1
	if last < 1 {
		return nil
	}
	start, err := outlines[route.From].contact(points[0], points[1])
	if err != nil {
		return err
	}
	end, err := outlines[route.To].contact(points[last], points[last-1])
	if err != nil || start == points[0] && end == points[last] {
		return err
	}
	paintOutlineEnds(group, route, start, end)
	return nil
}

func paintOutlineEnds(group *scene.Group, route *scene.Route, start, end geom.Point) {
	first := route.MarkerStart != ""
	for _, item := range group.Items {
		switch v := item.(type) {
		case *scene.Polyline:
			if v.Style == "edge" {
				v.Points = slices.Clone(route.Points)
				v.Points[0], v.Points[len(v.Points)-1] = start, end
			}
		case *scene.MarkerRef:
			if first {
				v.At, first = start, false
			} else {
				v.At = end
			}
		}
	}
}

func (o portOutline) contact(p, adjacent geom.Point) (geom.Point, error) {
	if o.kind == portNone || o.box.W < 2 || o.box.H < 2 {
		return p, nil
	}
	switch o.kind {
	case portDiamond, portEllipse:
		return o.symmetricContact(p, adjacent)
	case portCylinder:
		return o.cylinderContact(p, adjacent)
	case portStadium:
		return o.stadiumContact(p, adjacent)
	case portHexagon:
		return o.hexagonContact(p, adjacent)
	case portLeanRight, portLeanLeft, portTrapBottom, portTrapTop, portOdd:
		return o.slantedContact(p, adjacent)
	case portDocument:
		return o.documentContact(p, adjacent)
	default:
		return p, nil
	}
}

func (o portOutline) symmetricContact(p, adjacent geom.Point) (geom.Point, error) {
	if p.Y == adjacent.Y && p.X != adjacent.X {
		x, err := o.along(p, adjacent.X)
		return geom.Point{X: x, Y: p.Y}, err
	}
	if p.X != adjacent.X || p.Y == adjacent.Y {
		return p, nil
	}
	b := o.box
	o.box = geom.Rect{X: b.Y, Y: b.X, W: b.H, H: b.W}
	y, err := o.along(geom.Point{X: p.Y, Y: p.X}, adjacent.Y)
	return geom.Point{X: p.X, Y: y}, err
}

func ellipseReach64(r, q, k int64) (int64, error) {
	hi, low := bits.Mul64(uint64(r*r), uint64(q*q-k*k))
	square, _ := bits.Div64(hi, low, uint64(q*q))
	return geom.Isqrt(int64(square))
}

func (o portOutline) along(p geom.Point, neighbour int32) (int32, error) {
	lo, r, q := int64(o.box.X), int64(o.box.W/2), int64(o.box.H/2)
	if r <= 0 || q <= 0 {
		return p.X, nil
	}
	var sign int64
	switch {
	case p.X == o.box.X && neighbour < p.X:
		sign = -1
	case int64(p.X) == lo+int64(o.box.W) && neighbour > p.X:
		sign = 1
	default:
		return p.X, nil
	}
	k := abs64(int64(p.Y) - int64(o.box.Y) - q)
	if k > q {
		return p.X, nil
	}
	if o.kind == portDiamond {
		return stateCoordinate(lo + r + sign*(r*(q-k)/q))
	}
	reach, err := ellipseReach64(r, q, k)
	if err != nil {
		return 0, err
	}
	return stateCoordinate(lo + r + sign*reach)
}

func (o portOutline) cylinderContact(p, adjacent geom.Point) (geom.Point, error) {
	if p.X != adjacent.X || p.Y == adjacent.Y {
		return p, nil
	}
	b := o.box
	ry := ryTop(b)
	q := int64(b.W / 2)
	if ry <= 0 || q <= 0 {
		return p, nil
	}
	k := abs64(int64(p.X) - int64(b.X) - q)
	if k > q {
		return p, nil
	}
	reach, err := ellipseReach64(ry, q, k)
	if err != nil {
		return geom.Point{}, err
	}
	return cylinderBoundaryContact(b, p, adjacent, reach)
}

func cylinderBoundaryContact(b geom.Rect, p, adjacent geom.Point, reach int64) (geom.Point, error) {
	var y64 int64
	switch {
	case p.Y == b.Y && adjacent.Y < p.Y:
		y64 = int64(b.Y) + ryTop(b) - reach
	case int64(p.Y) == int64(b.Y)+int64(b.H) && adjacent.Y > p.Y:
		y64 = int64(b.Y) + int64(b.H) - ryTop(b) + reach
	default:
		return p, nil
	}
	y, err := stateCoordinate(y64)
	return geom.Point{X: p.X, Y: y}, err
}

func ryTop(b geom.Rect) int64 {
	return int64(min(int32(384), b.H/4))
}

func stadiumHorizontalContact(b geom.Rect, p, adjacent geom.Point, r, cy int64) (geom.Point, bool, error) {
	if p.Y != adjacent.Y || p.X == adjacent.X {
		return p, false, nil
	}
	k := abs64(int64(p.Y) - cy)
	if k > r {
		return p, false, nil
	}
	reach, err := geom.Isqrt(r*r - k*k)
	if err != nil {
		return geom.Point{}, false, err
	}
	var x64 int64
	switch {
	case p.X == b.X && adjacent.X < p.X:
		x64 = int64(b.X) + r - reach
	case int64(p.X) == int64(b.X)+int64(b.W) && adjacent.X > p.X:
		x64 = int64(b.X) + int64(b.W) - r + reach
	default:
		return p, false, nil
	}
	x, err := stateCoordinate(x64)
	return geom.Point{X: x, Y: p.Y}, true, err
}

func stadiumCapReach(x64, leftCX, rightCX, r int64) (int64, bool, error) {
	if x64 >= leftCX && x64 <= rightCX {
		return 0, false, nil
	}
	cx := leftCX
	if x64 > rightCX {
		cx = rightCX
	}
	k := abs64(x64 - cx)
	if k > r {
		return 0, false, nil
	}
	reach, err := geom.Isqrt(r*r - k*k)
	return reach, true, err
}

func stadiumVerticalContact(b geom.Rect, p, adjacent geom.Point, r, cy int64) (geom.Point, bool, error) {
	if p.X != adjacent.X || p.Y == adjacent.Y {
		return p, false, nil
	}
	reach, ok, err := stadiumCapReach(int64(p.X), int64(b.X)+r, int64(b.X)+int64(b.W)-r, r)
	if err != nil || !ok {
		return geom.Point{}, false, err
	}
	var y64 int64
	switch {
	case p.Y == b.Y && adjacent.Y < p.Y:
		y64 = cy - reach
	case int64(p.Y) == int64(b.Y)+int64(b.H) && adjacent.Y > p.Y:
		y64 = cy + reach
	default:
		return p, false, nil
	}
	y, err := stateCoordinate(y64)
	return geom.Point{X: p.X, Y: y}, true, err
}

func verticalStadiumCapCenter(y, topCY, bottomCY int64) (int64, bool) {
	if y < topCY {
		return topCY, true
	}
	if y > bottomCY {
		return bottomCY, true
	}
	return 0, false
}

func verticalStadiumHorizontalX(b geom.Rect, p, adjacent geom.Point, cx, reach int64) (int64, bool) {
	switch {
	case p.X == b.X && adjacent.X < p.X:
		return cx - reach, true
	case int64(p.X) == int64(b.X)+int64(b.W) && adjacent.X > p.X:
		return cx + reach, true
	default:
		return 0, false
	}
}

func verticalStadiumHorizontalContact(b geom.Rect, p, adjacent geom.Point, r, cx, topCY, bottomCY int64) (geom.Point, bool, error) {
	if p.Y != adjacent.Y || p.X == adjacent.X {
		return p, false, nil
	}
	cy, capped := verticalStadiumCapCenter(int64(p.Y), topCY, bottomCY)
	if !capped {
		return p, false, nil
	}
	k := abs64(int64(p.Y) - cy)
	if k > r {
		return p, false, nil
	}
	reach, err := geom.Isqrt(r*r - k*k)
	if err != nil {
		return geom.Point{}, false, err
	}
	x64, ok := verticalStadiumHorizontalX(b, p, adjacent, cx, reach)
	if !ok {
		return p, false, nil
	}
	x, err := stateCoordinate(x64)
	return geom.Point{X: x, Y: p.Y}, true, err
}

func verticalStadiumVerticalContact(b geom.Rect, p, adjacent geom.Point, r, cx, topCY, bottomCY int64) (geom.Point, bool, error) {
	if p.X != adjacent.X || p.Y == adjacent.Y {
		return p, false, nil
	}
	k := abs64(int64(p.X) - cx)
	if k > r {
		return p, false, nil
	}
	reach, err := geom.Isqrt(r*r - k*k)
	if err != nil {
		return geom.Point{}, false, err
	}
	var y64 int64
	switch {
	case p.Y == b.Y && adjacent.Y < p.Y:
		y64 = topCY - reach
	case int64(p.Y) == int64(b.Y)+int64(b.H) && adjacent.Y > p.Y:
		y64 = bottomCY + reach
	default:
		return p, false, nil
	}
	y, err := stateCoordinate(y64)
	return geom.Point{X: p.X, Y: y}, true, err
}

func verticalStadiumContact(b geom.Rect, p, adjacent geom.Point, r int64) (geom.Point, error) {
	cx := int64(b.X) + int64(b.W/2)
	topCY := int64(b.Y) + r
	bottomCY := int64(b.Y) + int64(b.H) - r
	if contact, ok, err := verticalStadiumHorizontalContact(b, p, adjacent, r, cx, topCY, bottomCY); ok || err != nil {
		return contact, err
	}
	if contact, ok, err := verticalStadiumVerticalContact(b, p, adjacent, r, cx, topCY, bottomCY); ok || err != nil {
		return contact, err
	}
	return p, nil
}

func horizontalStadiumContact(b geom.Rect, p, adjacent geom.Point, r int64) (geom.Point, error) {
	cy := int64(b.Y) + int64(b.H/2)
	if contact, ok, err := stadiumHorizontalContact(b, p, adjacent, r, cy); ok || err != nil {
		return contact, err
	}
	if contact, ok, err := stadiumVerticalContact(b, p, adjacent, r, cy); ok || err != nil {
		return contact, err
	}
	return p, nil
}

func (o portOutline) stadiumContact(p, adjacent geom.Point) (geom.Point, error) {
	b := o.box
	r := int64(min(b.W, b.H) / 2)
	if r <= 0 {
		return p, nil
	}
	if b.H > b.W {
		return verticalStadiumContact(b, p, adjacent, r)
	}
	return horizontalStadiumContact(b, p, adjacent, r)
}

func (o portOutline) hexagonContact(p, adjacent geom.Point) (geom.Point, error) {
	b := o.box
	inset := int64(min(b.H/2, b.W/4))
	q := int64(b.H / 2)
	w2 := int64(b.W / 2)
	if q <= 0 || w2 <= 0 {
		return p, nil
	}
	if p.Y == adjacent.Y && p.X != adjacent.X {
		return hexagonSideContact(b, p, adjacent, inset, q)
	}
	if p.X == adjacent.X && p.Y != adjacent.Y && inset > 0 {
		return hexagonCapContact(b, p, adjacent, inset, q, w2)
	}
	return p, nil
}

func hexagonSideContact(b geom.Rect, p, adjacent geom.Point, inset, q int64) (geom.Point, error) {
	k := abs64(int64(p.Y) - int64(b.Y) - q)
	if k > q {
		return p, nil
	}
	shift := inset * k / q
	var x64 int64
	switch {
	case p.X == b.X && adjacent.X < p.X:
		x64 = int64(b.X) + shift
	case int64(p.X) == int64(b.X)+int64(b.W) && adjacent.X > p.X:
		x64 = int64(b.X) + int64(b.W) - shift
	default:
		return p, nil
	}
	x, err := stateCoordinate(x64)
	return geom.Point{X: x, Y: p.Y}, err
}

func hexagonCapContact(b geom.Rect, p, adjacent geom.Point, inset, q, w2 int64) (geom.Point, error) {
	kx := abs64(int64(p.X) - int64(b.X) - w2)
	if kx <= w2-inset || kx > w2 {
		return p, nil
	}
	shift := q * (kx - (w2 - inset)) / inset
	var y64 int64
	switch {
	case p.Y == b.Y && adjacent.Y < p.Y:
		y64 = int64(b.Y) + shift
	case int64(p.Y) == int64(b.Y)+int64(b.H) && adjacent.Y > p.Y:
		y64 = int64(b.Y) + int64(b.H) - shift
	default:
		return p, nil
	}
	y, err := stateCoordinate(y64)
	return geom.Point{X: p.X, Y: y}, err
}

func documentWavePoint(b geom.Rect, index int64) (int64, int64) {
	amplitude := int64(b.H / 8)
	baseline := int64(b.Y) + int64(b.H) - amplitude
	px := int64(b.X) + geom.FloorDiv(int64(b.W)*index, 32)
	angle := int32(index * 2048)
	py := baseline + geom.FloorDiv(amplitude*int64(geom.SinQ15(angle)), 32768)
	return px, py
}

func documentWaveY(b geom.Rect, x int32) (int32, error) {
	x64 := int64(x)
	x0, y0 := documentWavePoint(b, 0)
	if x64 <= x0 {
		return stateCoordinate(y0)
	}
	for index := int64(1); index <= 32; index++ {
		x1, y1 := documentWavePoint(b, index)
		if x64 > x1 {
			x0, y0 = x1, y1
			continue
		}
		if x1 == x0 {
			return stateCoordinate(y1)
		}
		y := y0 + geom.FloorDiv((y1-y0)*(x64-x0), x1-x0)
		return stateCoordinate(y)
	}
	_, y := documentWavePoint(b, 32)
	return stateCoordinate(y)
}

func (o portOutline) documentContact(p, adjacent geom.Point) (geom.Point, error) {
	if p.X != adjacent.X || p.Y == adjacent.Y {
		return p, nil
	}
	b := o.box
	bottom := int64(b.Y) + int64(b.H)
	if int64(p.Y) != bottom || adjacent.Y <= p.Y {
		return p, nil
	}
	y, err := documentWaveY(b, p.X)
	return geom.Point{X: p.X, Y: y}, err
}

func slantedPolygon(b geom.Rect, kind portKind) []geom.Point {
	inset := min(b.H/2, b.W/4)
	right := b.X + b.W
	bottom := b.Y + b.H
	cy := b.Y + b.H/2
	switch kind {
	case portLeanRight:
		return []geom.Point{{X: b.X + inset, Y: b.Y}, {X: right, Y: b.Y}, {X: right - inset, Y: bottom}, {X: b.X, Y: bottom}}
	case portLeanLeft:
		return []geom.Point{{X: b.X, Y: b.Y}, {X: right - inset, Y: b.Y}, {X: right, Y: bottom}, {X: b.X + inset, Y: bottom}}
	case portTrapBottom:
		return []geom.Point{{X: b.X + inset, Y: b.Y}, {X: right - inset, Y: b.Y}, {X: right, Y: bottom}, {X: b.X, Y: bottom}}
	case portTrapTop:
		return []geom.Point{{X: b.X, Y: b.Y}, {X: right, Y: b.Y}, {X: right - inset, Y: bottom}, {X: b.X + inset, Y: bottom}}
	case portOdd:
		return []geom.Point{{X: b.X, Y: b.Y}, {X: right, Y: b.Y}, {X: right, Y: bottom}, {X: b.X, Y: bottom}, {X: b.X + inset, Y: cy}}
	}
	return nil
}

func verticalEdgeIntersection(a, b geom.Point, x int64) (int64, bool) {
	x0, x1 := int64(a.X), int64(b.X)
	if x0 == x1 {
		if x != x0 {
			return 0, false
		}
		return int64(a.Y), true
	}
	if x < min(x0, x1) || x > max(x0, x1) {
		return 0, false
	}
	y0, y1 := int64(a.Y), int64(b.Y)
	return y0 + geom.FloorDiv((y1-y0)*(x-x0), x1-x0), true
}

func verticalPolygonContact(points []geom.Point, p geom.Point, top bool) (geom.Point, bool, error) {
	if len(points) < 3 {
		return p, false, nil
	}
	x := int64(p.X)
	best := int64(p.Y)
	found := false
	for i, a := range points {
		b := points[(i+1)%len(points)]
		y, ok := verticalEdgeIntersection(a, b, x)
		if !ok {
			continue
		}
		if !found || top && y < best || !top && y > best {
			best = y
			found = true
		}
	}
	if !found {
		return p, false, nil
	}
	y, err := stateCoordinate(best)
	return geom.Point{X: p.X, Y: y}, true, err
}

func (o portOutline) slantedVerticalContact(p, adjacent geom.Point) (geom.Point, error) {
	b := o.box
	top := p.Y == b.Y && adjacent.Y < p.Y
	bottom := int64(p.Y) == int64(b.Y)+int64(b.H) && adjacent.Y > p.Y
	if !top && !bottom {
		return p, nil
	}
	contact, ok, err := verticalPolygonContact(slantedPolygon(b, o.kind), p, top)
	if err != nil || !ok {
		return contact, err
	}
	return contact, nil
}

func (o portOutline) slantedContact(p, adjacent geom.Point) (geom.Point, error) {
	if p.X == adjacent.X && p.Y != adjacent.Y {
		return o.slantedVerticalContact(p, adjacent)
	}
	leftShift, rightShift, ok := o.validSlantedShifts(p, adjacent)
	if !ok {
		return p, nil
	}
	return slantedBoundaryContact(o.box, p, adjacent, leftShift, rightShift)
}

func (o portOutline) validSlantedShifts(p, adjacent geom.Point) (int64, int64, bool) {
	if p.Y != adjacent.Y || p.X == adjacent.X {
		return 0, 0, false
	}
	b := o.box
	h := int64(b.H)
	t := int64(p.Y) - int64(b.Y)
	if h <= 0 || t < 0 || t > h {
		return 0, 0, false
	}
	return o.slantedShifts(b, t, h)
}

func slantedBoundaryContact(b geom.Rect, p, adjacent geom.Point, leftShift, rightShift int64) (geom.Point, error) {
	var x64 int64
	switch {
	case p.X == b.X && adjacent.X < p.X:
		x64 = int64(b.X) + leftShift
	case int64(p.X) == int64(b.X)+int64(b.W) && adjacent.X > p.X:
		x64 = int64(b.X) + int64(b.W) - rightShift
	default:
		return p, nil
	}
	x, err := stateCoordinate(x64)
	return geom.Point{X: x, Y: p.Y}, err
}

func (o portOutline) slantedShifts(b geom.Rect, t, h int64) (int64, int64, bool) {
	inset := int64(min(b.H/2, b.W/4))
	switch o.kind {
	case portLeanRight:
		return inset * (h - t) / h, inset * t / h, true
	case portLeanLeft:
		return inset * t / h, inset * (h - t) / h, true
	case portTrapBottom:
		return inset * (h - t) / h, inset * (h - t) / h, true
	case portTrapTop:
		return inset * t / h, inset * t / h, true
	case portOdd:
		return oddSlantShift(t, int64(b.H), inset)
	}
	return 0, 0, false
}

func oddSlantShift(t, h, inset int64) (int64, int64, bool) {
	q := h / 2
	if q <= 0 {
		return 0, 0, false
	}
	k := abs64(t - q)
	if k > q {
		return 0, 0, false
	}
	return inset * (q - k) / q, 0, true
}
