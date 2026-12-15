package layout

import (
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestSwimlaneRadicalRemainsJoinedWhenItMoves(t *testing.T) {
	for _, direction := range []string{"TB", "BT", "LR", "RL"} {
		t.Run(direction+"/title", func(t *testing.T) {
			s := swimlaneWithRadical(t, direction, `subgraph lane["$$\sqrt{x}$$"]
A
end`)
			assertJoinedRadical(t, s, "lane")
		})
		t.Run(direction+"/strip", func(t *testing.T) {
			s := swimlaneWithRadical(t, direction, `subgraph Alpha
  A(Start here)
  A2{Check?}
end
subgraph Beta
  B{Answer?<br/>maybe}
  B --Yes--> C(Answer)
end
A --> A2
A2 --> B
B -->|"$$\sqrt{longword}$$"| A`)
			for _, label := range s.Labels {
				if label.Text != `$$\sqrt{longword}$$` {
					continue
				}
				ink := assertJoinedRadical(t, s, label.Owner)
				require.GreaterOrEqual(t, ink.X, label.Rect.X)
				require.GreaterOrEqual(t, ink.Y, label.Rect.Y)
				require.LessOrEqual(t, ink.X+ink.W, label.Rect.X+label.Rect.W)
				require.LessOrEqual(t, ink.Y+ink.H, label.Rect.Y+label.Rect.H)
				return
			}
			t.Fatal("missing formula label")
		})
	}
}

func swimlaneWithRadical(t *testing.T, direction, body string) scene.Scene {
	t.Helper()
	source := "swimlane-beta " + direction + "\n" + body + "\n"
	input, err := ParseDiagram([]byte(source)).Input(scene.ProfileVector, scene.Options{})
	require.NoError(t, err)
	return step14Scene(t, input)
}

func assertJoinedRadical(t *testing.T, s scene.Scene, owner string) geom.Rect {
	t.Helper()
	group := usecaseGroup(s, owner)
	require.NotNil(t, group, "missing group %s", owner)
	var bar *scene.Rect
	var sign *scene.Polyline
	var letters *scene.Text
	for _, item := range group.Items {
		switch v := item.(type) {
		case *scene.Rect:
			if v.Style == "rule" {
				bar = v
			}
		case *scene.Polyline:
			if v.Style == "rule" {
				sign = v
			}
		case *scene.Text:
			letters = v
		}
	}
	require.NotNil(t, bar)
	require.NotNil(t, sign)
	require.NotNil(t, letters)
	require.NotEmpty(t, sign.Points)
	tip := sign.Points[len(sign.Points)-1]
	require.Equal(t, tip, geom.Point{X: bar.Rect.X, Y: bar.Rect.Y}, "the bar must start at the radical tip")
	require.Less(t, bar.Rect.H, letters.Rect.H, "the bar must not grow to fill the lane")
	require.Equal(t, letters.Rect.X+letters.Rect.W, bar.Rect.X+bar.Rect.W, "the bar ends at the radicand")
	return bar.Rect
}
