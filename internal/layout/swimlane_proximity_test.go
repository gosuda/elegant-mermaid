package layout

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestSwimlaneDecisionsKeepEachCaptionBesideItsOwnConnector(t *testing.T) {
	for _, diagram := range []string{
		"swimlanes~0006.mmd",
		"swimlanes~0011.mmd",
		"swimlanes~pr-check~10-node-placement.mmd",
	} {
		t.Run(diagram, func(t *testing.T) {
			source, err := os.ReadFile(filepath.Join("..", "..", "corpus", "swimlane", "mermaid", diagram))
			require.NoError(t, err)
			in, err := ParseDiagram(source).Input(scene.ProfileVector, scene.Options{})
			require.NoError(t, err)
			s := step14Scene(t, in)
			assertVectorLabelClearance(t, s)
			routes := make(map[string]scene.Route, len(s.Routes))
			for _, route := range s.Routes {
				routes[route.ID] = route
			}
			for _, label := range s.Labels {
				if route, ok := routes[label.Owner]; ok {
					assertNearConnector(t, route, label)
				}
			}
		})
	}
}

func assertNearConnector(t *testing.T, route scene.Route, label scene.Label) {
	t.Helper()
	border, err := geom.Inflate(label.Rect, 4*64+1)
	require.NoError(t, err)
	beside, err := geom.PolylineHitsRect(route.Points, border)
	require.NoError(t, err)
	require.True(t, beside, "%q is detached from %s", label.Text, label.Owner)
}
