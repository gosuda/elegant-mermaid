package layout

import (
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestSoleLabelPortsMeetThePaintedEllipse(t *testing.T) {
	for _, direction := range []string{"TB", "BT", "LR", "RL"} {
		for _, shape := range []string{"", "A@{business:true}\nB@{business:true}\n"} {
			t.Run(direction, func(t *testing.T) {
				src := "usecase-beta\ndirection " + direction + "\n" + shape + "A -- \"WWWWWWWW\" --> B\n"
				s := usecaseScene(t, src, scene.ProfileVector)
				require.Len(t, s.Routes, 1)
				r := s.Routes[0]
				require.GreaterOrEqual(t, len(r.Points), 2)
				assertEllipseTip(t, s, r.From, r.Points[0])
				assertEllipseTip(t, s, r.To, r.Points[len(r.Points)-1])
				assertVectorLabelClearance(t, s)
			})
		}
	}
}

func assertEllipseTip(t *testing.T, s scene.Scene, owner string, point geom.Point) {
	t.Helper()
	group := usecaseGroup(s, owner)
	require.NotNil(t, group)
	for _, item := range group.Items {
		ellipse, ok := item.(*scene.Ellipse)
		if !ok {
			continue
		}
		tips := []geom.Point{
			{X: ellipse.CX - ellipse.RX, Y: ellipse.CY},
			{X: ellipse.CX + ellipse.RX, Y: ellipse.CY},
			{X: ellipse.CX, Y: ellipse.CY - ellipse.RY},
			{X: ellipse.CX, Y: ellipse.CY + ellipse.RY},
		}
		require.Contains(t, tips, point, "connector misses the outline of %s", owner)
		return
	}
	t.Fatalf("no ellipse for %s", owner)
}

func TestDirectionalRelationsClearMathWithNoTextGlyphs(t *testing.T) {
	for _, side := range []string{"D", "U", "L", "R"} {
		src := "C4Context\nSystem(a, \"A\")\nSystem(b, \"B\")\nRel_" + side + `(a,b,"$$\frac{\quad}{\quad}$$")` + "\n"
		s := step14Scene(t, c4InputFromSource(t, src, scene.ProfileVector))
		require.Len(t, s.Labels, 1)
		require.Positive(t, s.Labels[0].Rect.W)
		require.Positive(t, s.Labels[0].Rect.H)
		assertVectorLabelClearance(t, s)
	}
}
