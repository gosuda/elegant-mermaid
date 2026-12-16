package layout

import (
	"strings"
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestSwimlaneStackMovesOnlyItsOwnTextAndFormula(t *testing.T) {
	for _, direction := range []string{"TB", "BT", "LR", "RL"} {
		t.Run(direction, func(t *testing.T) {
			source := `swimlane-beta ` + direction + `
subgraph Alpha
  A(Start here)
  A2{Check?}
end
subgraph Beta
  B{Answer?<br/>maybe}
  B --Yes--> C(Answer)
end
A --> A2
A2 --> B
B --> A
`
			in, err := ParseDiagram([]byte(source)).Input(scene.ProfileVector, scene.Options{})
			require.NoError(t, err)
			owner := in.Routes[len(in.Routes)-1].ID
			for _, txt := range []string{"x", strings.Repeat("a", 20)} {
				trial := in
				trial.Labels = []Label{{ID: "word", Owner: owner, Text: txt}, {ID: "root", Owner: owner, Text: `$$\sqrt{longword}$$`}}
				s := step14Scene(t, trial)
				require.Len(t, s.Labels, 2)
				checkStackedInk(t, s, owner)
			}
		})
	}
}

func checkStackedInk(t *testing.T, s scene.Scene, owner string) {
	t.Helper()
	var word, sign, bar bool
	for _, part := range usecaseGroup(s, owner).Items {
		switch v := part.(type) {
		case *scene.Text:
			if v.Role == scene.TextRoleLabel {
				word = true
				require.Equal(t, s.Labels[0].Rect, v.Rect, "the word must not follow the radical")
			}
		case *scene.Rect:
			if v.Style == "rule" {
				bar = true
				inside, err := geom.Contains(s.Labels[1].Rect, v.Rect)
				require.NoError(t, err)
				require.True(t, inside, "the overbar left the formula")
			}
		case *scene.Polyline:
			if v.Style == "rule" {
				sign = true
				require.Equal(t, s.Labels[1].Rect.X, v.Points[0].X, "the radical left the formula")
			}
		}
	}
	require.True(t, word && sign && bar, "all three parts must survive relocation")
}
