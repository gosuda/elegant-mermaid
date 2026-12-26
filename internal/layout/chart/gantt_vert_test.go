package chart_test

import (
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/gosuda/elegant-mermaid/internal/cells"
	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

func TestGanttSameDateAndClampedVertEventsPackIntoSeparateRows(t *testing.T) {
	sameDate := strings.Join([]string{
		"gantt",
		"  dateFormat YYYY-MM-DD",
		"  section Release",
		"  Build :a1, 2026-01-01, 2026-01-20",
		"  Review :vert, v1, 2026-01-11, 0d",
		"  Launch :vert, v2, 2026-01-11, 0d",
	}, "\n")
	single := strings.Join([]string{
		"gantt",
		"  dateFormat YYYY-MM-DD",
		"  section Release",
		"  Build :a1, 2026-01-01, 2026-01-20",
		"  Review :vert, v1, 2026-01-11, 0d",
	}, "\n")
	edgeEnds := strings.Join([]string{
		"gantt",
		"  dateFormat YYYY-MM-DD",
		"  section Edges",
		"  Window :a1, 2026-01-01, 2026-01-30",
		"  Left edge opening rehearsal freeze :vert, l1, 2026-01-01, 0d",
		"  Left edge security signoff checkpoint :vert, l2, 2026-01-02, 0d",
		"  Right edge final cutover window :vert, r1, 2026-01-29, 0d",
		"  Right edge post-cutover verification :vert, r2, 2026-01-30, 0d",
	}, "\n")

	for _, profile := range []scene.Profile{scene.ProfileVector, scene.ProfileCell} {
		sSingle := ganttSceneOf(t, single, profile)
		sDual := ganttSceneOf(t, sameDate, profile)

		// Isolated marker and task bar remain stationary.
		require.Equal(t, ganttBox(t, sSingle, "t0"), ganttBox(t, sDual, "t0"))
		require.Equal(t, ganttBox(t, sSingle, "t1"), ganttBox(t, sDual, "t1"))
		require.Equal(t, ganttBox(t, sSingle, "t1").X, ganttBox(t, sDual, "t2").X)

		labelRect := func(s scene.Scene, text string) geom.Rect {
			for _, l := range s.Labels {
				if l.Text == text {
					require.NotEmpty(t, l.Lines, "profile=%s label=%s should be shown", profile, text)
					return l.Rect
				}
			}
			t.Fatalf("missing label %q", text)
			return geom.Rect{}
		}
		reviewSingle := labelRect(sSingle, "Review")
		reviewDual := labelRect(sDual, "Review")
		launchDual := labelRect(sDual, "Launch")
		require.Equal(t, reviewSingle, reviewDual, "first marker label stays on baseline")
		require.GreaterOrEqual(t, launchDual.Y, reviewDual.Y+reviewDual.H, "second colliding marker packs onto next row")
		require.LessOrEqual(t, launchDual.Y+launchDual.H, sDual.Canvas.H, "canvas grows to contain packed rows")

		if profile == scene.ProfileCell {
			res, err := cells.Render(sDual, cells.Options{})
			require.NoError(t, err)
			require.Zero(t, res.RefusedClusters)
			txt := string(res.Text)
			require.Equal(t, 1, strings.Count(txt, "Review"), txt)
			require.Equal(t, 1, strings.Count(txt, "Launch"), txt)
		}

		sEdges := ganttSceneOf(t, edgeEnds, profile)
		l1 := labelRect(sEdges, "Left edge opening rehearsal freeze")
		l2 := labelRect(sEdges, "Left edge security signoff checkpoint")
		r1 := labelRect(sEdges, "Right edge final cutover window")
		r2 := labelRect(sEdges, "Right edge post-cutover verification")
		require.GreaterOrEqual(t, l1.X, int32(0))
		require.LessOrEqual(t, r2.X+r2.W, sEdges.Canvas.W)
		require.GreaterOrEqual(t, l2.Y, l1.Y+l1.H)
		require.GreaterOrEqual(t, r2.Y, r1.Y+r1.H)
		require.LessOrEqual(t, max(l2.Y+l2.H, r2.Y+r2.H), sEdges.Canvas.H)
	}
}
