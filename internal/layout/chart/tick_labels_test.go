package chart_test

import (
	"cmp"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

func tickDumpLabels(t *testing.T, s scene.Scene, axis string) []scene.Label {
	t.Helper()
	prefix := axis + ".t"
	var out []scene.Label
	for _, l := range s.Labels {
		suffix, ok := strings.CutPrefix(l.ID, prefix)
		if !ok {
			continue
		}
		if _, err := strconv.Atoi(suffix); err == nil {
			out = append(out, l)
		}
	}
	require.NotEmpty(t, out, "axis %s", axis)
	return out
}

type tickTextKey struct {
	rect geom.Rect
	text string
}

func tickText(text *scene.Text) string {
	var b strings.Builder
	for _, line := range text.Lines {
		for _, run := range line {
			b.WriteString(run.Text)
		}
	}
	return b.String()
}

func renderedTickRects(s scene.Scene, ticks []scene.Label) []geom.Rect {
	counts := make(map[tickTextKey]int, len(ticks))
	for _, tick := range ticks {
		counts[tickTextKey{rect: tick.Rect, text: tick.Text}]++
	}
	var out []geom.Rect
	for _, g := range s.Groups {
		for _, item := range g.Items {
			text, ok := item.(*scene.Text)
			if !ok {
				continue
			}
			key := tickTextKey{rect: text.Rect, text: tickText(text)}
			if counts[key] == 0 {
				continue
			}
			counts[key]--
			out = append(out, text.Rect)
		}
	}
	return out
}

func tickStartSpan(vertical bool) func(geom.Rect) (int64, int64) {
	if vertical {
		return func(r geom.Rect) (int64, int64) { return int64(r.Y), int64(r.H) }
	}
	return func(r geom.Rect) (int64, int64) { return int64(r.X), int64(r.W) }
}

func requireSpacedRenderedTicks(t *testing.T, s scene.Scene, axis string, vertical bool) []geom.Rect {
	t.Helper()
	ticks := tickDumpLabels(t, s, axis)
	for _, tick := range ticks {
		require.Positive(t, tick.Rect.W, tick.ID)
		require.Positive(t, tick.Rect.H, tick.ID)
		require.NotEmpty(t, tick.Lines, tick.ID)
	}
	rendered := renderedTickRects(s, ticks)
	require.NotEmpty(t, rendered, axis)
	require.LessOrEqual(t, len(rendered), len(ticks), axis)
	spanOf := tickStartSpan(vertical)
	start := func(r geom.Rect) int64 {
		left, _ := spanOf(r)
		return left
	}
	x, y := ticks[0].Rect, ticks[len(ticks)-1].Rect
	require.Contains(t, rendered, x, axis)
	require.Contains(t, rendered, y, axis)
	clearance := int64(256)
	if vertical {
		clearance = 0
	}
	slices.SortFunc(rendered, func(a, b geom.Rect) int {
		return cmp.Compare(start(a), start(b))
	})
	for i := 1; i < len(rendered); i++ {
		left, width := spanOf(rendered[i-1])
		require.GreaterOrEqual(t, start(rendered[i])-left-width, clearance, axis)
	}
	return rendered
}

func requirePolylineCount(t *testing.T, s scene.Scene, want int) {
	t.Helper()
	got := 0
	for _, g := range s.Groups {
		if g.Role != scene.GroupRoleDecor {
			continue
		}
		for _, item := range g.Items {
			if _, ok := item.(*scene.Polyline); ok {
				got++
			}
		}
	}
	require.Equal(t, want, got)
}

func crowdedXYSource(horizontal bool, count int) string {
	categories := make([]string, count)
	values := make([]string, count)
	for i := range count {
		categories[i] = strings.Repeat(string(rune('a'+i%26)), 12) + strconv.Itoa(i)
		values[i] = "1"
	}
	var b strings.Builder
	if horizontal {
		b.WriteString("xychart horizontal\nx-axis [")
	} else {
		b.WriteString("xychart\nx-axis [")
	}
	b.WriteString(strings.Join(categories, ", "))
	b.WriteString("]\n")
	if horizontal {
		b.WriteString("y-axis 0 --> 10\n")
	}
	b.WriteString("bar [")
	b.WriteString(strings.Join(values, ", "))
	b.WriteString("]\n")
	return b.String()
}

func TestGanttDenseDateLabelsCullOnBothAxes(t *testing.T) {
	s := ganttSceneOf(t, "gantt\ndateFormat YYYY-MM-DD\ntickInterval 1day\ntopAxis\nOne :a, 2014-01-01, 30d\n", scene.ProfileVector)
	bottom := requireSpacedRenderedTicks(t, s, "x", false)
	top := requireSpacedRenderedTicks(t, s, "xt", false)
	ticks := tickDumpLabels(t, s, "x")
	require.Len(t, tickDumpLabels(t, s, "xt"), len(ticks))
	require.Less(t, len(bottom), len(ticks))
	require.Less(t, len(top), len(ticks))
	requirePolylineCount(t, s, 2+3*len(ticks))
}

func TestGanttSparseDateLabelsAllRender(t *testing.T) {
	s := ganttSceneOf(t, "gantt\ndateFormat YYYY-MM-DD\ntickInterval 1day\nOne :a, 2014-01-01, 5d\n", scene.ProfileVector)
	rendered := requireSpacedRenderedTicks(t, s, "x", false)
	ticks := tickDumpLabels(t, s, "x")
	require.Equal(t, len(ticks), len(rendered))
	requirePolylineCount(t, s, 1+2*len(ticks))
}

func TestXYCrowdedCategoryLabelsCull(t *testing.T) {
	s := sceneOf(t, crowdedXYSource(false, 20), scene.ProfileVector)
	rendered := requireSpacedRenderedTicks(t, s, "x", false)
	ticks := tickDumpLabels(t, s, "x")
	require.Less(t, len(rendered), len(ticks))
	yticks := tickDumpLabels(t, s, "y")
	requirePolylineCount(t, s, 2+len(ticks)+len(yticks))
}

func TestXYHorizontalCrowdedCategoryLabelsCullAlongY(t *testing.T) {
	s := sceneOf(t, crowdedXYSource(true, 40), scene.ProfileVector)
	rendered := requireSpacedRenderedTicks(t, s, "x", true)
	ticks := tickDumpLabels(t, s, "x")
	require.Less(t, len(rendered), len(ticks))
	valueTicks := requireSpacedRenderedTicks(t, s, "y", false)
	yticks := tickDumpLabels(t, s, "y")
	require.Equal(t, len(yticks), len(valueTicks))
	requirePolylineCount(t, s, 2+len(ticks)+len(yticks))
}

func TestXYSparseTickLabelsAllRender(t *testing.T) {
	s := sceneOf(t, "xychart\nx-axis [a, b]\nbar [1, 2]\n", scene.ProfileVector)
	xticks := tickDumpLabels(t, s, "x")
	yticks := tickDumpLabels(t, s, "y")
	require.Equal(t, len(xticks), len(requireSpacedRenderedTicks(t, s, "x", false)))
	require.Equal(t, len(yticks), len(requireSpacedRenderedTicks(t, s, "y", true)))
	requirePolylineCount(t, s, 2+len(xticks)+len(yticks))
}
