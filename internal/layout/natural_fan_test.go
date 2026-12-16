package layout

import (
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestEqualPeersKeepTheirJunctionCentered(t *testing.T) {
	for _, pair := range [][2]string{
		{"CAR ||--o{ NAMED-DRIVER : allows", "PERSON }o..o{ NAMED-DRIVER : is"},
		{"NAMED-DRIVER }o--|| CAR : allows", "NAMED-DRIVER }o..o{ PERSON : is"},
	} {
		for _, direction := range []string{"TB", "BT", "LR", "RL"} {
			for _, first := range []int{0, 1} {
				source := "erDiagram\ndirection " + direction + "\n" + pair[first] + "\n" + pair[1-first] + "\n"
				t.Run(direction+"/"+pair[first], func(t *testing.T) {
					checkPeerJunction(t, source, direction)
				})
			}
		}
	}
}

func checkPeerJunction(t *testing.T, source, direction string) {
	t.Helper()
	s := swimlaneScene(t, source, scene.ProfileVector)
	require.Len(t, s.Routes, 2)
	require.Len(t, s.Labels, 2)
	assertVectorLabelClearance(t, s)
	cross := func(p geom.Point) int64 { return int64(p.X) }
	if direction == "LR" || direction == "RL" {
		cross = func(p geom.Point) int64 { return int64(p.Y) }
	}
	span := func(id string) (int64, int64) {
		b := sceneBox(t, s, id).Rect
		return cross(geom.Point{X: b.X, Y: b.Y}), cross(geom.Point{X: b.X + b.W, Y: b.Y + b.H})
	}
	const hub = "NAMED-DRIVER"
	left, right := span(hub)
	a, b := span("CAR")
	c, d := span("PERSON")
	require.InDelta(t, min(a, c)+max(b, d), left+right, 1, "a caption moved the shared node")
	var ports [2]int64
	var straight [2]bool
	for i, route := range s.Routes {
		first, last := route.Points[0], route.Points[len(route.Points)-1]
		if route.From == hub {
			first, last = last, first
		}
		ports[i] = cross(last)
		straight[i] = true
		for _, p := range route.Points {
			straight[i] = straight[i] && cross(p) == cross(first)
		}
	}
	require.Equal(t, straight[0], straight[1], "one peer became a false continuation")
	require.InDelta(t, left+right, ports[0]+ports[1], 1, "the ports favor one side")
	require.GreaterOrEqual(t, abs64(ports[1]-ports[0]), int64(8*64), "the two arms meet")
}
