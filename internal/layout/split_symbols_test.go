package layout

import (
	"math"
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestVectorBranchesTouchTheirPaintedSymbols(t *testing.T) {
	for _, direction := range []string{"TB", "BT", "LR", "RL"} {
		for _, test := range []struct{ kind, name, body string }{
			{"stateDiagram-v2", "choice", "state C <<choice>>\nA --> C : one\nB --> C : two\nC --> D : yes\nC --> E : no"},
			{"stateDiagram-v2", "circle", "[*] --> A : one\n[*] --> B : two\nA --> [*] : done\nB --> [*] : stop"},
			{"usecase-beta", "ellipse", "A(Alpha)\nB(Beta)\nC(Gamma)\nA --> B\nA --> C\nB --> D\nC --> D"},
			{"usecase-beta", "business", "A@{business:true}\nD@{business:true}\nA --> B\nA --> C\nB --> D\nC --> D"},
		} {
			t.Run(direction+"/"+test.name, func(t *testing.T) {
				src := test.kind + "\ndirection " + direction + "\n" + test.body + "\n"
				in, err := ParseDiagram([]byte(src)).Input(scene.ProfileVector, scene.Options{})
				require.NoError(t, err)
				s := step14Scene(t, in)
				require.Len(t, s.Routes, 4)
				for _, route := range s.Routes {
					checkPaintedEnds(t, s, route)
				}
			})
		}
	}
}

func checkPaintedEnds(t *testing.T, s scene.Scene, route scene.Route) {
	t.Helper()
	marker, line := c4EdgeEnds(t, s, route.ID)
	require.NotNil(t, line)
	require.GreaterOrEqual(t, len(line.Points), 2)
	require.Equal(t, line.Points[len(line.Points)-1], marker.At)
	start := onSymbolOutline(t, s, route.From, line.Points[0])
	end := onSymbolOutline(t, s, route.To, marker.At)
	require.True(t, start || end, "missing painted symbol on %s", route.ID)
}

func onSymbolOutline(t *testing.T, s scene.Scene, id string, tip geom.Point) bool {
	t.Helper()
	outline := requireNodeGroup(t, s, id).Items[0]
	switch shape := outline.(type) {
	case *scene.Polygon:
		top, right := shape.Points[0], shape.Points[1]
		dx := math.Abs(float64(tip.X - top.X))
		dy := math.Abs(float64(tip.Y - right.Y))
		require.InDelta(t, float64(right.X-top.X), dx+dy, 1, "detached choice %s", id)
	case *scene.Ellipse:
		x := float64(tip.X-shape.CX) / float64(shape.RX)
		y := float64(tip.Y-shape.CY) / float64(shape.RY)
		require.InDelta(t, 1, math.Hypot(x, y), 1/float64(min(shape.RX, shape.RY)), "detached ellipse %s", id)
	default:
		return false
	}
	return true
}

func TestUsecaseSourceAndTargetTipsStayOnSeparateEllipses(t *testing.T) {
	for _, direction := range []string{"LR", "RL", "TB", "BT"} {
		t.Run(direction, func(t *testing.T) {
			s := usecaseScene(t, "usecase-beta\ndirection "+direction+"\nA@{business:true}\nA <-- B\nA <-- C\nB --> D\nC --> D\n", scene.ProfileVector)
			require.Len(t, s.Routes, 4)
			for _, route := range s.Routes {
				marker, line := c4EdgeEnds(t, s, route.ID)
				require.NotNil(t, line)
				require.GreaterOrEqual(t, len(line.Points), 2)
				start, end := line.Points[0], line.Points[len(line.Points)-1]
				require.True(t, onSymbolOutline(t, s, route.From, start))
				require.True(t, onSymbolOutline(t, s, route.To, end))
				if route.From == "A" {
					require.Equal(t, start, marker.At, "source arrow switched ends")
				} else {
					require.Equal(t, end, marker.At, "target arrow switched ends")
				}
			}
		})
	}
}
