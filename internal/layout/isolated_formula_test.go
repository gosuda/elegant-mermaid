package layout

import (
	"strings"
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestIsolatedFormulaKeepsEveryGlyphAndRule(t *testing.T) {
	const formula = `$$\sqrt{longword}$$`
	for _, direction := range []string{"TB", "BT", "LR", "RL"} {
		t.Run(direction, func(t *testing.T) {
			body := "subgraph Outer\nsubgraph Inner\ndirection " + direction + "\n" +
				`B -->|"` + formula + `"| C["` + formula + `"]` + "\nend\nD\nend"
			s := swimlaneWithRadical(t, "TB", body)
			require.Len(t, s.Routes, 1)
			owner := s.Routes[0].ID
			assertFormulaAt(t, s, "C", sceneBox(t, s, "C").Rect)
			for _, label := range s.Labels {
				if label.Owner == owner {
					require.Equal(t, []string{formula}, label.Lines)
					assertFormulaAt(t, s, owner, label.Rect)
					return
				}
			}
			t.Fatal("the isolated edge lost its formula label")
		})
	}
}

func assertFormulaAt(t *testing.T, s scene.Scene, owner string, bounds geom.Rect) {
	t.Helper()
	bar := assertJoinedRadical(t, s, owner)
	inside, err := geom.Contains(bounds, bar)
	require.NoError(t, err)
	require.True(t, inside, "radical overbar escaped %s", owner)
	var word strings.Builder
	for _, text := range erTextItems(usecaseGroup(s, owner).Items) {
		for _, line := range text.Lines {
			for _, run := range line {
				word.WriteString(run.Text)
			}
		}
	}
	require.Equal(t, "longword", word.String(), "incomplete radicand for %s", owner)
}
