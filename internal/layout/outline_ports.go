package layout

import (
	"math/bits"
	"slices"
	"strings"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

type portOutline struct {
	box     geom.Rect
	diamond bool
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
		shape, _, _ := strings.Cut(node.Shape, ":")
		switch shape {
		case "choice", "sm-circ", "fr-circ", "usecaseEllipse", "usecaseBusiness":
			outlines[node.ID] = portOutline{box: s.Boxes[i].Rect, diamond: shape == "choice"}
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
	if o.box.W < 2 || o.box.H < 2 {
		return p, nil
	}
	if p.Y == adjacent.Y {
		x, err := o.along(p, adjacent.X)
		return geom.Point{X: x, Y: p.Y}, err
	}
	if p.X != adjacent.X {
		return p, nil
	}
	b := o.box
	o.box = geom.Rect{X: b.Y, Y: b.X, W: b.H, H: b.W}
	y, err := o.along(geom.Point{X: p.Y, Y: p.X}, adjacent.Y)
	return geom.Point{X: p.X, Y: y}, err
}

func (o portOutline) along(p geom.Point, neighbour int32) (int32, error) {
	lo, r, q := int64(o.box.X), int64(o.box.W/2), int64(o.box.H/2)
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
	if o.diamond {
		return stateCoordinate(lo + r + sign*(r*(q-k)/q))
	}
	hi, low := bits.Mul64(uint64(r*r), uint64(q*q-k*k))
	square, _ := bits.Div64(hi, low, uint64(q*q))
	reach, err := geom.Isqrt(int64(square))
	if err != nil {
		return 0, err
	}
	return stateCoordinate(lo + r + sign*reach)
}
