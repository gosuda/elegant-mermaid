package layout

import (
	"strings"
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestSwimlaneVacatedLabelDoesNotBlockAnotherEndpoint(t *testing.T) {
	for _, direction := range []string{"TB", "BT"} {
		t.Run(direction, func(t *testing.T) {
			text := strings.Repeat("a", 25)
			source := "swimlane-beta " + direction + `
  subgraph A
    a[A]
  end
  subgraph C
    c1[C]
  end
  subgraph B
    b[B]
  end
  a --> c1
  a -->|` + text + `| b
`
			input, err := ParseDiagram([]byte(source)).Input(scene.ProfileVector, scene.Options{})
			require.NoError(t, err)
			s, _, err := Layout(input)
			require.NoError(t, err, "a label moving outside the lanes cannot obstruct the stub to c1")
			require.Len(t, s.Routes, 2)
			require.Len(t, s.Labels, 1)
			label := s.Labels[0]
			require.Equal(t, text, label.Text)
			for _, box := range s.Boxes {
				require.Greater(t, label.Rect.X, box.Rect.X+box.Rect.W, "overlap with %s", box.ID)
			}
			assertVectorLabelClearance(t, s)
		})
	}
}
