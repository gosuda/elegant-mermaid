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
)

type portOutline struct {
	box  geom.Rect
	kind portKind
}

func portKindOf(raw string) portKind {
	shape, _, _ := strings.Cut(raw, ":")
	switch shape {
	case "choice", "diamond", "diam", "bpmn-gateway":
		return portDiamond
	case "sm-circ", "fr-circ", "usecaseEllipse", "usecaseBusiness",
		"circle", "f-circ", "cross-circ", "iconCircle",
		"doublecircle", "dbl-circ", "bpmn-start", "bpmn-end", "bpmn-intermediate", "bpmn-boundary",
		"ellipse":
		return portEllipse
	case "cylinder", "cyl", "h-cyl", "lin-cyl", "bpmn-data-store":
		return portCylinder
	case "stadium":
		return portStadium
	case "hexagon", "hex":
		return portHexagon
	case "lean_right", "lean-r":
		return portLeanRight
	case "lean_left", "lean-l":
		return portLeanLeft
	case "trapezoid", "trap-b":
		return portTrapBottom
	case "inv_trapezoid", "trap-t":
		return portTrapTop
	case "odd":
		return portOdd
	default:
		return portNone
	}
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
	ry := int64(min(int32(384), b.H/4))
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
	switch {
	case p.Y == b.Y && adjacent.Y < p.Y:
		y, err := stateCoordinate(int64(b.Y) + ry - reach)
		return geom.Point{X: p.X, Y: y}, err
	case int64(p.Y) == int64(b.Y)+int64(b.H) && adjacent.Y > p.Y:
		y, err := stateCoordinate(int64(b.Y) + int64(b.H) - ry + reach)
		return geom.Point{X: p.X, Y: y}, err
	default:
		return p, nil
	}
}

func (o portOutline) stadiumContact(p, adjacent geom.Point) (geom.Point, error) {
	b := o.box
	r := int64(min(b.W, b.H) / 2)
	if r <= 0 {
		return p, nil
	}
	if p.Y == adjacent.Y && p.X != adjacent.X {
		cy := int64(b.Y) + int64(b.H/2)
		k := abs64(int64(p.Y) - cy)
		if k > r {
			return p, nil
		}
		reach, err := geom.Isqrt(r*r - k*k)
		if err != nil {
			return geom.Point{}, err
		}
		switch {
		case p.X == b.X && adjacent.X < p.X:
			x, err := stateCoordinate(int64(b.X) + r - reach)
			return geom.Point{X: x, Y: p.Y}, err
		case int64(p.X) == int64(b.X)+int64(b.W) && adjacent.X > p.X:
			x, err := stateCoordinate(int64(b.X) + int64(b.W) - r + reach)
			return geom.Point{X: x, Y: p.Y}, err
		}
	}
	return p, nil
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
		k := abs64(int64(p.Y) - int64(b.Y) - q)
		if k > q {
			return p, nil
		}
		shift := inset * k / q
		switch {
		case p.X == b.X && adjacent.X < p.X:
			x, err := stateCoordinate(int64(b.X) + shift)
			return geom.Point{X: x, Y: p.Y}, err
		case int64(p.X) == int64(b.X)+int64(b.W) && adjacent.X > p.X:
			x, err := stateCoordinate(int64(b.X) + int64(b.W) - shift)
			return geom.Point{X: x, Y: p.Y}, err
		}
		return p, nil
	}
	if p.X == adjacent.X && p.Y != adjacent.Y && inset > 0 {
		kx := abs64(int64(p.X) - int64(b.X) - w2)
		if kx <= w2-inset || kx > w2 {
			return p, nil
		}
		shift := q * (kx - (w2 - inset)) / inset
		switch {
		case p.Y == b.Y && adjacent.Y < p.Y:
			y, err := stateCoordinate(int64(b.Y) + shift)
			return geom.Point{X: p.X, Y: y}, err
		case int64(p.Y) == int64(b.Y)+int64(b.H) && adjacent.Y > p.Y:
			y, err := stateCoordinate(int64(b.Y) + int64(b.H) - shift)
			return geom.Point{X: p.X, Y: y}, err
		}
	}
	return p, nil
}

func (o portOutline) slantedContact(p, adjacent geom.Point) (geom.Point, error) {
	if p.Y != adjacent.Y || p.X == adjacent.X {
		return p, nil
	}
	b := o.box
	h := int64(b.H)
	t := int64(p.Y) - int64(b.Y)
	if h <= 0 || t < 0 || t > h {
		return p, nil
	}
	inset := int64(min(b.H/2, b.W/4))
	var leftShift, rightShift int64
	switch o.kind {
	case portLeanRight:
		leftShift, rightShift = inset*(h-t)/h, inset*t/h
	case portLeanLeft:
		leftShift, rightShift = inset*t/h, inset*(h-t)/h
	case portTrapBottom:
		leftShift, rightShift = inset*(h-t)/h, inset*(h-t)/h
	case portTrapTop:
		leftShift, rightShift = inset*t/h, inset*t/h
	case portOdd:
		q := int64(b.H / 2)
		if q <= 0 {
			return p, nil
		}
		k := abs64(int64(p.Y) - int64(b.Y) - q)
		if k > q {
			return p, nil
		}
		leftShift, rightShift = inset*(q-k)/q, 0
	}
	switch {
	case p.X == b.X && adjacent.X < p.X:
		x, err := stateCoordinate(int64(b.X) + leftShift)
		return geom.Point{X: x, Y: p.Y}, err
	case int64(p.X) == int64(b.X)+int64(b.W) && adjacent.X > p.X:
		x, err := stateCoordinate(int64(b.X) + int64(b.W) - rightShift)
		return geom.Point{X: x, Y: p.Y}, err
	default:
		return p, nil
	}
}
