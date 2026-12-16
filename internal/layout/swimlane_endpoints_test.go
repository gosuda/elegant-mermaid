package layout

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestCrossBandLinesNeverDoubleBackThroughEndpointText(t *testing.T) {
	for _, file := range []string{
		"swimlanes~pr-check~4-car-fun-sales-tb.mmd",
		"swimlanes~pr-check~5-car-fun-sales-wide-tb.mmd",
		"swimlanes~pr-check~mermaid-work.mmd",
	} {
		t.Run(file, func(t *testing.T) {
			source, err := os.ReadFile(filepath.Join("..", "..", "corpus", "swimlane", "mermaid", file))
			require.NoError(t, err)
			s := swimlaneScene(t, string(source), scene.ProfileVector)
			for _, route := range s.Routes {
				for _, id := range []string{route.From, route.To} {
					box := sceneBox(t, s, id)
					if box.Role != scene.RoleNode {
						continue
					}
					hit, err := geom.PolylineHitsRect(route.Points, box.Rect)
					require.NoError(t, err)
					require.False(t, hit, "%s runs through its endpoint %s", route.ID, id)
				}
			}
		})
	}
}
