package layout

import (
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestIsolatedHeadingClearsChildrenAndFrame(t *testing.T) {
	for _, direction := range []string{"LR", "RL", "TB", "BT"} {
		t.Run(direction, func(t *testing.T) {
			src := "flowchart TB\nsubgraph Inner\ndirection " + direction + "\nA --> B\nend\n"
			s := swimlaneScene(t, src, scene.ProfileVector)
			title := flowchartOwnerText(s, "Inner")
			require.NotNil(t, title)
			padded, err := geom.Inflate(title.Rect, 4*64)
			require.NoError(t, err)
			inside, err := geom.Contains(sceneBox(t, s, "Inner").Rect, padded)
			require.NoError(t, err)
			require.True(t, inside, "heading touches the outside border")
			for _, id := range []string{"A", "B"} {
				hit, err := geom.Intersects(sceneBox(t, s, id).Rect, padded)
				require.NoError(t, err)
				require.False(t, hit, "heading touches child %s", id)
			}
		})
	}
}
