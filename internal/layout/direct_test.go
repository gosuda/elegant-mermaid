package layout

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestClearFacingPortsDoNotDetourAroundEmptySpace(t *testing.T) {
	architecture := "architecture/mermaid/architecture~pr-check~should-render-a-deterministic-layout-with-an-explicit-seed-override.mmd"
	cycle := "flowchart/beautiful-mermaid/src~__tests__~testdata~ascii~back_reference_from_child.mmd"
	for _, test := range []struct {
		name, file string
		profile    scene.Profile
	}{
		{"pinned sides", architecture, scene.ProfileVector},
		{"pinned terminal sides", architecture, scene.ProfileCell},
		{"clear return below B", cycle, scene.ProfileVector},
	} {
		t.Run(test.name, func(t *testing.T) {
			source, err := os.ReadFile(filepath.Join("..", "..", "corpus", test.file))
			require.NoError(t, err)
			in, err := ParseDiagram(source).Input(test.profile, scene.Options{})
			require.NoError(t, err)
			s := step14Scene(t, in)
			require.Len(t, s.Routes, len(in.Routes))
			for i, r := range s.Routes {
				require.Equal(t, in.Routes[i].Orthogonal, r.Orthogonal)
				assertUnbent(t, r)
			}
		})
	}
}

func TestTerminalReturnSkirtsTheMiddleBox(t *testing.T) {
	s := swimlaneScene(t, "graph LR\nA --> B --> C --> A\n", scene.ProfileCell)
	require.Len(t, s.Routes, 3)
	b := sceneBox(t, s, "B").Rect
	back := s.Routes[2].Points
	padded, err := geom.Inflate(b, 1)
	require.NoError(t, err)
	hit, err := geom.PolylineHitsRect(back, padded)
	require.NoError(t, err)
	require.False(t, hit, "the return disappears into the middle border")
}

func assertUnbent(t *testing.T, r scene.Route) {
	t.Helper()
	require.GreaterOrEqual(t, len(r.Points), 2)
	a, b := r.Points[0], r.Points[len(r.Points)-1]
	require.NotEqual(t, a, b)
	var distance int64
	for i, p := range r.Points[1:] {
		q := r.Points[i]
		distance += abs64(int64(p.X)-int64(q.X)) + abs64(int64(p.Y)-int64(q.Y))
	}
	require.True(t, a.X == b.X || a.Y == b.Y, "route %s: %v", r.ID, r.Points)
	require.Equal(t, abs64(int64(a.X)-int64(b.X))+abs64(int64(a.Y)-int64(b.Y)), distance, "%s: %v", r.ID, r.Points)
}

func TestReciprocalArrowsShareTheCenterNotTheLine(t *testing.T) {
	for _, direction := range []string{"LR", "RL", "TB", "BT"} {
		t.Run(direction, func(t *testing.T) {
			s := swimlaneScene(t, "flowchart "+direction+"\nA --> B\nB --> A\n", scene.ProfileVector)
			require.Len(t, s.Routes, 2)
			for _, r := range s.Routes {
				assertUnbent(t, r)
				marker, line := c4EdgeEnds(t, s, r.ID)
				require.Equal(t, r.Points, line.Points)
				require.Equal(t, r.Points[len(r.Points)-1], marker.At)
			}
			a, b := s.Routes[0].Points, s.Routes[1].Points
			checkExchangePorts(t, sceneBox(t, s, "A").Rect, a[0], b[len(b)-1])
			checkExchangePorts(t, sceneBox(t, s, "B").Rect, a[len(a)-1], b[0])
		})
	}
}

func checkExchangePorts(t *testing.T, box geom.Rect, a, b geom.Point) {
	t.Helper()
	lo, hi, center := a.X, b.X, 2*box.X+box.W
	if a.X == b.X {
		lo, hi, center = a.Y, b.Y, 2*box.Y+box.H
	}
	require.GreaterOrEqual(t, abs64(int64(lo)-int64(hi)), int64(8*64))
	require.InDelta(t, center, lo+hi, 1, "both directions need equal visual weight")
}

func TestSharedMindmapForkStaysCentered(t *testing.T) {
	s := swimlaneScene(t, "mindmap\n  Root\n    A\n      B\n      C\n", scene.ProfileVector)
	require.Len(t, s.Routes, 3)
	var starts []geom.Point
	for _, r := range s.Routes[1:] {
		b := sceneBox(t, s, r.From).Rect
		p := r.Points[0]
		require.InDelta(t, int64(b.Y)*2+int64(b.H), 2*int64(p.Y), 1)
		starts = append(starts, p)
	}
	require.Equal(t, starts[0], starts[1], "removing bends split a common trunk")
}

func TestBlockedLinksAndSelfLoopsStayVisible(t *testing.T) {
	s := swimlaneScene(t, "flowchart TB\nA --> B[A much wider blocking node] --> C\nA --> C\nC --> C\n", scene.ProfileVector)
	require.Len(t, s.Routes, 4)
	obstacle, err := geom.Inflate(sceneBox(t, s, "B").Rect, 4*64)
	require.NoError(t, err)
	hit, err := geom.PolylineHitsRect(s.Routes[2].Points, obstacle)
	require.NoError(t, err)
	require.False(t, hit)
	require.Greater(t, len(s.Routes[3].Points), 2, "a self-loop needs a visible return path")
}
