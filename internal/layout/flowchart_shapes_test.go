package layout

import (
	"fmt"
	"math"
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/cells"
	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestFlowchartSelectedShapesAndAliasesMatch(t *testing.T) {
	shorthand := "flowchart LR\n  A(Start) --> B{Valid?} --> C[(Store)] --> D((End))\n  E([Pill]) --> F[[Sub]] --> G{{Prep}} --> H(((Stop)))\n"
	explicit := "flowchart LR\n  A@{ shape: rounded, label: \"Start\" } --> B@{ shape: diam, label: \"Valid?\" } --> C@{ shape: cyl, label: \"Store\" } --> D@{ shape: circle, label: \"End\" }\n  E@{ shape: stadium, label: \"Pill\" } --> F@{ shape: fr-rect, label: \"Sub\" } --> G@{ shape: hex, label: \"Prep\" } --> H@{ shape: dbl-circ, label: \"Stop\" }\n"
	for _, profile := range []scene.Profile{scene.ProfileVector, scene.ProfileCell} {
		inA, okA := inputSourceProfile(t, []byte(shorthand), profile)
		inB, okB := inputSourceProfile(t, []byte(explicit), profile)
		require.True(t, okA)
		require.True(t, okB)
		sA, _, err := Layout(inA)
		require.NoError(t, err)
		sB, _, err := Layout(inB)
		require.NoError(t, err)
		require.Equal(t, sA.Boxes, sB.Boxes)
		require.Equal(t, sA.Routes, sB.Routes)
		require.Equal(t, len(sA.Groups), len(sB.Groups))
		for i := range sA.Groups {
			require.Equal(t, sA.Groups[i].Owner, sB.Groups[i].Owner)
			require.Equal(t, sA.Groups[i].Items, sB.Groups[i].Items, "profile=%s owner=%s", profile, sA.Groups[i].Owner)
		}
		if profile == scene.ProfileVector {
			_, okRound := nodeGroup(&sA, "A").Items[0].(*scene.RoundRect)
			require.True(t, okRound, "A(Start) should emit RoundRect")
			poly, okDiam := nodeGroup(&sA, "B").Items[0].(*scene.Polygon)
			require.True(t, okDiam && len(poly.Points) == 4, "B{Valid?} should emit 4-point diamond Polygon")
			require.NotEqual(t, poly.Points[0].X, poly.Points[1].X)
			require.NotEqual(t, poly.Points[0].Y, poly.Points[1].Y)
			_, okCyl := nodeGroup(&sA, "C").Items[0].(*scene.Path)
			require.True(t, okCyl, "C[(Store)] should emit cylinder Path")
			ell, okCirc := nodeGroup(&sA, "D").Items[0].(*scene.Ellipse)
			require.True(t, okCirc && ell.RX == ell.RY, "D((End)) should emit circular Ellipse")
		} else {
			res, err := cells.Render(sA, cells.Options{})
			require.NoError(t, err)
			require.Zero(t, res.RefusedClusters, "%s", res.Text)
		}
	}
}

func onDiamondRect(r geom.Rect, p geom.Point) bool {
	rx, ry := float64(r.W/2), float64(r.H/2)
	cx, cy := float64(r.X)+rx, float64(r.Y)+ry
	v := math.Abs(float64(p.X)-cx)/rx + math.Abs(float64(p.Y)-cy)/ry
	return math.Abs(v-1.0) <= 0.02
}

func onCircleRect(r geom.Rect, p geom.Point) bool {
	rx, ry := float64(r.W/2), float64(r.H/2)
	cx, cy := float64(r.X)+rx, float64(r.Y)+ry
	dx, dy := (float64(p.X)-cx)/rx, (float64(p.Y)-cy)/ry
	return math.Abs(math.Hypot(dx, dy)-1.0) <= 0.02
}

func onCylinderRect(r geom.Rect, p geom.Point) bool {
	if p.X == r.X || p.X == r.X+r.W {
		return p.Y >= r.Y && p.Y <= r.Y+r.H
	}
	ry := float64(min(int32(384), r.H/4))
	rx := float64(r.W / 2)
	cx := float64(r.X) + rx
	topCY := float64(r.Y) + ry
	botCY := float64(r.Y+r.H) - ry
	dx := (float64(p.X) - cx) / rx
	dTop := math.Hypot(dx, (float64(p.Y)-topCY)/ry)
	dBot := math.Hypot(dx, (float64(p.Y)-botCY)/ry)
	return math.Abs(dTop-1.0) <= 0.03 || math.Abs(dBot-1.0) <= 0.03
}

func requireFlowchartEndpoint(t *testing.T, dir, nodeID string, rects map[string]geom.Rect, p geom.Point) {
	t.Helper()
	switch nodeID {
	case "B":
		require.True(t, onDiamondRect(rects["B"], p), "dir=%s diamond contact=%v rect=%v", dir, p, rects["B"])
	case "C":
		require.True(t, onCylinderRect(rects["C"], p), "dir=%s cylinder contact=%v rect=%v", dir, p, rects["C"])
	case "D":
		require.True(t, onCircleRect(rects["D"], p), "dir=%s circle contact=%v rect=%v", dir, p, rects["D"])
	}
}

func flowchartEdgeWire(g *scene.Group) (*scene.Polyline, []*scene.MarkerRef) {
	var wire *scene.Polyline
	var markers []*scene.MarkerRef
	for _, it := range g.Items {
		switch v := it.(type) {
		case *scene.Polyline:
			if v.Style == "edge" {
				wire = v
			}
		case *scene.MarkerRef:
			markers = append(markers, v)
		}
	}
	return wire, markers
}

func requireFlowchartVectorEdges(t *testing.T, s scene.Scene, dir string, rects map[string]geom.Rect) {
	t.Helper()
	edgeIdx := 0
	for _, g := range s.Groups {
		if g.Role != scene.GroupRoleEdge {
			continue
		}
		route := s.Routes[edgeIdx]
		edgeIdx++
		wire, markers := flowchartEdgeWire(g)
		require.NotNil(t, wire)
		start, end := wire.Points[0], wire.Points[len(wire.Points)-1]
		require.Len(t, markers, 1)
		require.Equal(t, end, markers[0].At, "dir=%s route=%s->%s", dir, route.From, route.To)
		requireFlowchartEndpoint(t, dir, route.From, rects, start)
		requireFlowchartEndpoint(t, dir, route.To, rects, end)
	}
}

func requireFlowchartCellScene(t *testing.T, src string) {
	t.Helper()
	cellIn, ok := inputSourceProfile(t, []byte(src), scene.ProfileCell)
	require.True(t, ok)
	cellScene, _, err := Layout(cellIn)
	require.NoError(t, err)
	cellOut, err := cells.Render(cellScene, cells.Options{})
	require.NoError(t, err)
	require.Zero(t, cellOut.RefusedClusters, "%s", cellOut.Text)
}

func requireFlowchartPerimeterDirection(t *testing.T, dir string) {
	t.Helper()
	src := "flowchart " + dir + "\n" +
		"  A(Start verification pipeline) --> B{Is incoming payload valid and signed?}\n" +
		"  B -->|yes| C[(Primary event store)] --> D((Completed))\n" +
		"  C -->|retry| B\n" +
		"  D -->|audit| C\n"
	in, ok := inputSourceProfile(t, []byte(src), scene.ProfileVector)
	require.True(t, ok)
	s, _, err := Layout(in)
	require.NoError(t, err)
	valid, err := s.Check()
	require.NoError(t, err)
	require.True(t, valid)

	rects := map[string]geom.Rect{}
	for _, b := range s.Boxes {
		rects[b.ID] = b.Rect
	}
	requireFlowchartVectorEdges(t, s, dir, rects)
	requireFlowchartCellScene(t, src)
}

func TestFlowchartPerimeterContactsAcrossDirectionsAndReturnEdges(t *testing.T) {
	for _, dir := range []string{"LR", "TB"} {
		requireFlowchartPerimeterDirection(t, dir)
	}
}

func onStadiumRect(r geom.Rect, p geom.Point) bool {
	radius := float64(min(r.W, r.H) / 2)
	if radius <= 0 {
		return false
	}
	cy := float64(r.Y) + float64(r.H)/2
	leftCX := float64(r.X) + radius
	rightCX := float64(r.X+r.W) - radius
	x, y := float64(p.X), float64(p.Y)
	if x >= leftCX && x <= rightCX {
		return math.Abs(y-float64(r.Y)) <= 1 || math.Abs(y-float64(r.Y+r.H)) <= 1
	}
	cx := leftCX
	if x > rightCX {
		cx = rightCX
	}
	return math.Abs(math.Hypot((x-cx)/radius, (y-cy)/radius)-1) <= 0.03
}

func TestFlowchartStadiumVerticalPortsMeetCaps(t *testing.T) {
	src := "flowchart TB\n  A([A]) --> B\n  A --> C\n  A --> D\n  A --> E\n"
	in, ok := inputSourceProfile(t, []byte(src), scene.ProfileVector)
	require.True(t, ok)
	s, _, err := Layout(in)
	require.NoError(t, err)
	var box geom.Rect
	for _, b := range s.Boxes {
		if b.ID == "A" {
			box = b.Rect
		}
	}
	require.NotZero(t, box.W)
	for _, g := range s.Groups {
		if g.Role != scene.GroupRoleEdge {
			continue
		}
		wire, _ := flowchartEdgeWire(g)
		require.NotNil(t, wire)
		start := wire.Points[0]
		require.True(t, onStadiumRect(box, start), "contact=%v box=%v", start, box)
	}
}

func onSegment(a, b, p geom.Point, tolerance float64) bool {
	ax, ay := float64(a.X), float64(a.Y)
	bx, by := float64(b.X), float64(b.Y)
	px, py := float64(p.X), float64(p.Y)
	dx, dy := bx-ax, by-ay
	length := math.Hypot(dx, dy)
	if length == 0 {
		return math.Hypot(px-ax, py-ay) <= tolerance
	}
	cross := math.Abs((px-ax)*dy-(py-ay)*dx) / length
	dot := (px-ax)*dx + (py-ay)*dy
	return cross <= tolerance && dot >= -tolerance && dot <= length*length+tolerance
}

func onTrapBottomRect(r geom.Rect, p geom.Point) bool {
	inset := min(r.H/2, r.W/4)
	right := r.X + r.W
	bottom := r.Y + r.H
	topLeft := geom.Point{X: r.X + inset, Y: r.Y}
	topRight := geom.Point{X: right - inset, Y: r.Y}
	bottomRight := geom.Point{X: right, Y: bottom}
	bottomLeft := geom.Point{X: r.X, Y: bottom}
	return onSegment(topLeft, topRight, p, 2) ||
		onSegment(topRight, bottomRight, p, 2) ||
		onSegment(bottomRight, bottomLeft, p, 2) ||
		onSegment(bottomLeft, topLeft, p, 2)
}

func TestFlowchartTrapezoidVerticalPortsMeetClippedCorners(t *testing.T) {
	src := "flowchart TB\n  A@{ shape: trap-b, label: \"Trapezoid\" }\n"
	for i := range 14 {
		src += fmt.Sprintf("  N%d --> A\n", i)
	}
	in, ok := inputSourceProfile(t, []byte(src), scene.ProfileVector)
	require.True(t, ok)
	s, _, err := Layout(in)
	require.NoError(t, err)
	var box geom.Rect
	for _, b := range s.Boxes {
		if b.ID == "A" {
			box = b.Rect
		}
	}
	require.NotZero(t, box.W)
	for _, g := range s.Groups {
		if g.Role != scene.GroupRoleEdge {
			continue
		}
		wire, _ := flowchartEdgeWire(g)
		require.NotNil(t, wire)
		end := wire.Points[len(wire.Points)-1]
		require.True(t, onTrapBottomRect(box, end), "contact=%v box=%v", end, box)
	}
}

func TestFlowchartDocumentPortsMeetTheWave(t *testing.T) {
	for _, shape := range []string{"doc", "lin-doc"} {
		src := "flowchart TB\n  A@{ shape: " + shape + ", label: \"Document\" }\n  A --> B\n"
		in, ok := inputSourceProfile(t, []byte(src), scene.ProfileVector)
		require.True(t, ok)
		s, _, err := Layout(in)
		require.NoError(t, err)
		var box geom.Rect
		for _, b := range s.Boxes {
			if b.ID == "A" {
				box = b.Rect
			}
		}
		require.NotZero(t, box.W)
		var wire *scene.Polyline
		for _, g := range s.Groups {
			if g.Role != scene.GroupRoleEdge {
				continue
			}
			wire, _ = flowchartEdgeWire(g)
		}
		require.NotNil(t, wire)
		start := wire.Points[0]
		bottom := box.Y + box.H
		require.Equal(t, box.X+box.W/2, start.X, "shape=%s", shape)
		require.Less(t, start.Y, bottom, "shape=%s contact=%v box=%v", shape, start, box)
	}
}

func inputSourceProfile(t *testing.T, src []byte, profile scene.Profile) (Input, bool) {
	t.Helper()
	d := ParseDiagram(src)
	in, err := d.Input(profile, scene.Options{})
	if err != nil {
		return Input{}, false
	}
	return in, true
}
