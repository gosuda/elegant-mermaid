package layout

import (
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestERJunctionCanAlignOneOutsideRailWithoutWidening(t *testing.T) {
	for _, direction := range []string{"TB", "BT"} {
		source := "erDiagram\n  direction " + direction + "\n  CAR ||--o{ NAMED-DRIVER : allows\n  PERSON }o..o{ NAMED-DRIVER : is\n"
		in, err := ParseDiagram([]byte(source)).Input(scene.ProfileVector, scene.Options{})
		require.NoError(t, err)
		s := step14Scene(t, in)
		require.Len(t, s.Routes, 2)
		assertVectorLabelClearance(t, s)
		m, err := scene.MeasureMetrics(&s.Dump, 0)
		require.NoError(t, err)
		require.True(t, m.HardOK)
		require.LessOrEqual(t, int(m.Bends), 2, "one of the two parallel label columns fits the end face")
		var right, junction int32
		for _, box := range s.Boxes {
			if box.ID == s.Routes[0].To {
				junction = box.Rect.X + box.Rect.W
			} else {
				right = max(right, box.Rect.X+box.Rect.W)
			}
		}
		require.LessOrEqual(t, junction, right, "the junction must stay within the other rank's span")
	}
}
