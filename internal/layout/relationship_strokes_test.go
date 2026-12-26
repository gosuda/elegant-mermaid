package layout

import (
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestRelationshipMathStaysInItsLabelWhenTheWireMoves(t *testing.T) {
	for _, expression := range []string{`$$\sqrt{x}$$`, `$$\left[x\right]$$`} {
		for _, source := range []string{
			"C4Context\nSystem(a, \"A\")\nSystem(b, \"B\")\nRel_D(a,b,\"" + expression + "\")\n",
			"swimlane-beta LR\nsubgraph one\nA(Start)\nend\nsubgraph two\nB(End)\nend\nA -->|\"" + expression + "\"| B\n",
		} {
			d := ParseDiagram([]byte(source))
			require.Empty(t, d.Diagnostics)
			in, err := d.Input(scene.ProfileVector, scene.Options{})
			require.NoError(t, err)
			t.Run(in.Kind+"/"+expression, func(t *testing.T) {
				s := step14Scene(t, in)
				require.Len(t, s.Routes, 1)
				assertMathStrokeBox(t, s, s.Routes[0])
			})
		}
	}
}

func assertMathStrokeBox(t *testing.T, s scene.Scene, route scene.Route) {
	t.Helper()
	for _, label := range s.Labels {
		if label.Owner != route.ID {
			continue
		}
		r := label.Rect
		var found bool
		for _, item := range usecaseGroup(s, label.Owner).Items {
			line, ok := item.(*scene.Polyline)
			if !ok || line.Style != "rule" {
				continue
			}
			found = true
			for _, p := range line.Points {
				require.True(t, r.X <= p.X && p.X <= r.X+r.W && r.Y <= p.Y && p.Y <= r.Y+r.H,
					"formula point %v left its label %v", p, r)
			}
		}
		require.True(t, found, "no mathematical strokes for %q", label.Text)
		return
	}
	t.Fatal("edge lost its label")
}
