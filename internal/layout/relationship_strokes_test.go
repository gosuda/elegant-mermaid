package layout

import (
	"os"
	"strings"
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/layout/layered"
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

func TestStateBoundaryMathStaysInItsMovedLabel(t *testing.T) {
	raw, err := os.ReadFile("../../corpus/state/mermaid/state-diagram-v2~nightly-check~should-render-edge-labels-correctly.mmd")
	require.NoError(t, err)
	source := strings.Replace(string(raw), "State2_____________ --> State7_____________   : Transition4_____", "State2_____________ --> State7_____________   : $$\\frac{1}{2}$$", 1)
	require.NotEqual(t, string(raw), source)
	in := adaptState(t, source, scene.ProfileVector)

	base, err := layered.LayoutFamily(familyInput(in), layered.Options{Scene: resolveOptions(in.Options)})
	require.NoError(t, err)
	final, _, err := layoutState(in)
	require.NoError(t, err)
	var label scene.Label
	for _, candidate := range final.Labels {
		if strings.Contains(candidate.Text, "frac") {
			label = candidate
			break
		}
	}
	require.NotEmpty(t, label.ID, "missing math transition label")
	var baseLabel scene.Label
	for _, candidate := range base.Labels {
		if candidate.ID == label.ID {
			baseLabel = candidate
			break
		}
	}
	require.NotEqual(t, baseLabel.Rect, label.Rect, "boundary refinement did not move the math caption")
	for _, route := range final.Routes {
		if route.ID == label.Owner {
			assertMathStrokeBox(t, final, route)
			return
		}
	}
	t.Fatal("math transition lost its route")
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
			points := mathRulePoints(item)
			if len(points) == 0 {
				continue
			}
			found = true
			assertPointsInsideRect(t, points, r)
		}
		require.True(t, found, "no mathematical strokes for %q", label.Text)
		return
	}
	t.Fatal("edge lost its label")
}

func mathRulePoints(item scene.Primitive) []geom.Point {
	switch part := item.(type) {
	case *scene.Polyline:
		if part.Style == "rule" {
			return part.Points
		}
	case *scene.Rect:
		if part.Style == "rule" {
			return []geom.Point{{X: part.Rect.X, Y: part.Rect.Y}, {X: part.Rect.X + part.Rect.W, Y: part.Rect.Y + part.Rect.H}}
		}
	}
	return nil
}

func assertPointsInsideRect(t *testing.T, points []geom.Point, r geom.Rect) {
	t.Helper()
	for _, p := range points {
		require.True(t, r.X <= p.X && p.X <= r.X+r.W && r.Y <= p.Y && p.Y <= r.Y+r.H,
			"formula point %v left its label %v", p, r)
	}
}
