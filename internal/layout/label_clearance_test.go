package layout

import (
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestForwardConnectorLabelClearance(t *testing.T) {
	const orders = "    CUSTOMER ||--o{ ORDER : places\n    ORDER ||--|{ LINE_ITEM : contains\n"
	const flow = "CUSTOMER -->|places online| ORDER\nORDER -->|contains| LINE_ITEM\n"
	cases := []struct {
		name, source, first string
		direction           scene.Direction
	}{
		{"orders/TB", "erDiagram\n" + orders, "places", scene.DirectionTB},
		{"orders/LR", "erDiagram\n    direction LR\n" + orders, "places", scene.DirectionLR},
		{"flowchart/TB", "flowchart TB\n" + flow, "places online", scene.DirectionTB},
		{"flowchart/LR", "flowchart LR\n" + flow, "places online", scene.DirectionLR},
	}
	for _, tc := range cases {
		for _, mode := range []struct {
			profile scene.Profile
			gap     int32
		}{{scene.ProfileVector, 4 * 64}, {scene.ProfileCell, 1}} {
			t.Run(tc.name+"/"+mode.profile.String(), func(t *testing.T) {
				d := ParseDiagram([]byte(tc.source))
				require.Empty(t, d.Diagnostics)
				in, err := d.Input(mode.profile, scene.Options{})
				require.NoError(t, err)
				s := step14Scene(t, in)
				require.Equal(t, tc.direction, s.Options.Direction)
				want := []string{tc.first, "contains"}
				require.Len(t, s.Labels, len(want))
				require.Len(t, s.Routes, len(want))
				for i, label := range s.Labels {
					require.Equal(t, want[i], label.Text)
					require.Equal(t, []string{want[i]}, label.Lines)
					require.Equal(t, s.Routes[i].ID, label.Owner)
					assertForwardLabelGap(t, label, s.Routes[i], tc.direction, mode.gap)
				}
				if mode.profile == scene.ProfileCell {
					assertCellText(t, s, want...)
				}
			})
		}
	}
}

func assertForwardLabelGap(t *testing.T, label scene.Label, route scene.Route, direction scene.Direction, gap int32) {
	t.Helper()
	r := label.Rect
	require.Positive(t, r.W, label.Text)
	require.Positive(t, r.H, label.Text)
	if direction == scene.DirectionLR {
		r.X, r.Y, r.W, r.H = r.Y, r.X, r.H, r.W
	}
	alongside := false
	for i := 1; i < len(route.Points); i++ {
		a, b := route.Points[i-1], route.Points[i]
		if direction == scene.DirectionLR {
			a.X, a.Y, b.X, b.Y = a.Y, a.X, b.Y, b.X
		}
		if max(a.Y, b.Y) <= r.Y || min(a.Y, b.Y) >= r.Y+r.H {
			continue
		}
		alongside = alongside || a.X == b.X && a.Y != b.Y
		require.GreaterOrEqual(t, r.X-max(a.X, b.X), gap, "%q against segment %d of %v", label.Text, i, route.Points)
	}
	require.True(t, alongside, "no segment alongside %q at %v: %v", label.Text, label.Rect, route.Points)
}
