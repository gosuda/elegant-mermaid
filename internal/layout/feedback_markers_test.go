package layout

import (
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestFlowchartReturnRoutingPreservesMarkerSemantics(t *testing.T) {
	for _, arrow := range []string{"---", "-->", "<-->", "o--o", "x--x"} {
		t.Run(arrow, func(t *testing.T) {
			src := "flowchart TB\nA --> B\nB --> C\nC --> D\nD " + arrow + " B\nC " + arrow + " A\n"
			in, err := ParseDiagram([]byte(src)).Input(scene.ProfileVector, scene.Options{})
			require.NoError(t, err)
			planar := step14Scene(t, in)
			in.Options.Thoroughness = 1
			original := step14Scene(t, in)
			require.Len(t, planar.Routes, len(in.Routes))
			for i, r := range planar.Routes {
				declared := original.Routes[i]
				require.Equal(t, declared.ID, r.ID)
				require.Equal(t, declared.MarkerStart, r.MarkerStart, "start of %s", r.ID)
				require.Equal(t, declared.MarkerEnd, r.MarkerEnd, "end of %s", r.ID)
			}
		})
	}
}
