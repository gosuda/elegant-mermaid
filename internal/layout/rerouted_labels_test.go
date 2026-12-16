package layout

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestReroutedConnectorsClearTheirVectorLabels(t *testing.T) {
	for _, path := range []string{
		"c4/mermaid/c4~pr-check~directional-relationships.mmd",
		"state/maid/valid/nested-and-notes.mmd",
		"state/mermaid/state-diagram-v2~nightly-check~elk~elk-notes-keep-their-layout.mmd",
		"state/mermaid/state-diagram-v2~nightly-check~v2-should-render-a-state-with-a-note-together-with-another-state.mmd",
		"state/mermaid/state-diagram~pr-check~should-render-a-state-with-a-note-together-with-another-state.mmd",
		"swimlane/mermaid/swimlanes~pr-check~14-messy-layout.mmd",
		"swimlane/mermaid/swimlanes~pr-check~8-query-process-2.mmd",
		"swimlane/mermaid/swimlanes~pr-check~query-process.mmd",
		"swimlane/mermaid/swimlanes~pr-check~sales-process.mmd",
	} {
		t.Run(path, func(t *testing.T) {
			source, err := os.ReadFile(filepath.Join("..", "..", "corpus", path))
			require.NoError(t, err)
			input, err := ParseDiagram(source).Input(scene.ProfileVector, scene.Options{})
			require.NoError(t, err)
			s, _, err := Layout(input)
			require.NoError(t, err)
			assertVectorLabelClearance(t, s)
		})
	}
}

func assertVectorLabelClearance(t *testing.T, s scene.Scene) {
	t.Helper()
	routes := make(map[string]struct{}, len(s.Routes))
	for _, r := range s.Routes {
		routes[r.ID] = struct{}{}
		require.GreaterOrEqual(t, len(r.Points), 2)
	}
	checked := 0
	for _, l := range s.Labels {
		if _, ok := routes[l.Owner]; !ok {
			continue
		}
		clear, err := geom.Inflate(l.Rect, 4*64)
		require.NoError(t, err)
		for _, r := range s.Routes {
			hit, err := geom.PolylineHitsRect(r.Points, clear)
			require.NoError(t, err)
			if hit {
				t.Errorf("%s enters the clearance around %q on %s at %v", r.ID, l.Text, l.Owner, l.Rect)
			}
		}
		checked++
	}
	require.Positive(t, checked, "no relationship labels")
}
