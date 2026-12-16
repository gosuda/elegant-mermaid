package layout

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestSwimlaneCrossBandWiresClearPaintedHeadings(t *testing.T) {
	for _, name := range []string{"8-query-process-2", "sales-process", "pebr-2-edge-intrudes-lane-label", "14-messy-layout"} {
		t.Run(name, func(t *testing.T) {
			file := "swimlanes~pr-check~" + name + ".mmd"
			source, err := os.ReadFile(filepath.Join("..", "..", "corpus", "swimlane", "mermaid", file))
			require.NoError(t, err)
			in, err := ParseDiagram(source).Input(scene.ProfileVector, scene.Options{})
			require.NoError(t, err)
			s := step14Scene(t, in)
			lanes := topLevelLaneSet(s)
			require.Greater(t, len(lanes), 1)
			cross := 0
			for _, route := range s.Routes {
				if sceneBox(t, s, route.From).Parent != sceneBox(t, s, route.To).Parent {
					cross++
					assertClearOfHeadings(t, s, lanes, route)
				}
			}
			require.Positive(t, cross)
		})
	}
}

func assertClearOfHeadings(t *testing.T, s scene.Scene, lanes map[string]bool, route scene.Route) {
	t.Helper()
	for id := range lanes {
		title := flowchartOwnerText(s, id)
		require.NotNil(t, title)
		require.Positive(t, title.Rect.W)
		require.Positive(t, title.Rect.H)
		padded, err := geom.Inflate(title.Rect, 4*64)
		require.NoError(t, err)
		hit, err := geom.PolylineHitsRect(route.Points, padded)
		require.NoError(t, err)
		require.False(t, hit, "route %s crosses heading %s or its gutter", route.ID, id)
	}
}
