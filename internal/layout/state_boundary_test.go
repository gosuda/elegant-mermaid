package layout

import (
	"os"
	"strconv"
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/layout/layered"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestStateBoundaryRefinementRejectsRouteCaptionCollision(t *testing.T) {
	raw, err := os.ReadFile("../../corpus/state/mermaid/state-diagram-v2~nightly-check~should-render-edge-labels-correctly.mmd")
	require.NoError(t, err)
	source := string(raw)

	baseInput := adaptState(t, source, scene.ProfileVector)
	base, err := layered.LayoutFamily(familyInput(baseInput), layered.Options{Scene: resolveOptions(baseInput.Options)})
	require.NoError(t, err)

	labelIndex := -1
	for i := range base.Labels {
		if base.Labels[i].ID == "e9.label" {
			labelIndex = i
			break
		}
	}
	require.NotEqual(t, -1, labelIndex, "missing repeated transition caption")
	base.Labels[labelIndex].Rect = geom.Rect{X: 39550, Y: 55000, W: 100, H: 100}
	requireStateRoutesClearOfCaptions(t, &base)

	captionRects := stateCaptionRects(&base)

	refineInput := adaptState(t, source, scene.ProfileVector)
	refineStateGroupBoundaries(refineInput, &base)
	requireStateRoutesClearOfCaptions(t, &base)
	requireStateCaptionRects(t, &base, captionRects)
}

func stateCaptionRects(s *scene.Scene) map[string]geom.Rect {
	rects := make(map[string]geom.Rect)
	for _, group := range s.Groups {
		for itemIndex, item := range group.Items {
			text, ok := item.(*scene.Text)
			if ok && text.Role == scene.TextRoleLabel {
				rects[group.Owner+strconv.Itoa(itemIndex)] = text.Rect
			}
		}
	}
	return rects
}

func requireStateCaptionRects(t *testing.T, s *scene.Scene, want map[string]geom.Rect) {
	t.Helper()
	for _, group := range s.Groups {
		for itemIndex, item := range group.Items {
			text, ok := item.(*scene.Text)
			if ok && text.Role == scene.TextRoleLabel {
				require.Equal(t, want[group.Owner+strconv.Itoa(itemIndex)], text.Rect, "rejected refinement mutated caption %s item %d", group.Owner, itemIndex)
			}
		}
	}
}

func requireStateRoutesClearOfCaptions(t *testing.T, s *scene.Scene) {
	t.Helper()
	for _, label := range s.Labels {
		for _, route := range s.Routes {
			hit, err := geom.PolylineHitsRect(route.Points, label.Rect)
			require.NoError(t, err)
			require.False(t, hit, "route %s crosses caption %s at %v", route.ID, label.ID, label.Rect)
		}
	}
}
