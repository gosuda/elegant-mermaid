package layout

import (
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func adaptState(t *testing.T, src string, profile scene.Profile) Input {
	t.Helper()
	d := ParseDiagram([]byte(src))
	for _, diagnostic := range d.Diagnostics {
		require.NotEqual(t, "error", diagnostic.Severity.String(), "%s: %s", diagnostic.Code, diagnostic.Message)
	}
	in, err := d.Input(profile, scene.Options{})
	require.NoError(t, err)
	return in
}

func TestStateFixedSymbolsUseExactSizes(t *testing.T) {
	for _, profile := range []scene.Profile{scene.ProfileVector, scene.ProfileCell} {
		in := adaptState(t, "stateDiagram-v2\n[*] --> A\nA --> [*]\nstate forked <<fork>>\nstate decision <<choice>>\n", profile)
		for i, box := range in.Boxes {
			if box.Shape != "roundedRect" {
				require.True(t, in.Exact[i], "symbol %s must bypass measured sizing", box.ID)
			}
		}
	}
}

func TestStateLabeledTransitionsTouchPaintedSymbols(t *testing.T) {
	const choice = "state Decision <<choice>>\n"
	const incoming = choice + "Ready --> Decision : A\n"
	cases := []struct{ name, body string }{
		{"into choice", incoming},
		{"from choice", choice + "Decision --> Ready : A\n"},
		{"start", "[*] --> Ready : A\n"},
		{"end", "Ready --> [*] : A\n"},
		{"nested choice", "state Process {\ndirection TB\n" + incoming + "}\n"},
	}
	for _, direction := range []string{"TB", "BT", "LR", "RL"} {
		for _, tc := range cases {
			t.Run(direction+"/"+tc.name, func(t *testing.T) {
				src := "stateDiagram-v2\ndirection " + direction + "\n" + tc.body
				s, _, err := Layout(adaptState(t, src, scene.ProfileVector))
				require.NoError(t, err)
				requireStateSymbolContact(t, s)
			})
		}
	}
}

func requireStateSymbolContact(t *testing.T, s scene.Scene) {
	t.Helper()
	require.Len(t, s.Routes, 1)
	route := s.Routes[0]
	require.Len(t, s.Labels, 1)
	require.Equal(t, route.ID, s.Labels[0].Owner)
	marker, line := c4EdgeEnds(t, s, route.ID)
	require.NotNil(t, line)
	require.GreaterOrEqual(t, len(line.Points), 2)
	require.Equal(t, line.Points[len(line.Points)-1], marker.At)
	id, point := route.To, marker.At
	if route.To == "Ready" {
		id, point = route.From, line.Points[0]
	}
	items := requireNodeGroup(t, s, id).Items
	if id == "Decision" {
		require.NotEmpty(t, items)
		diamond, ok := items[0].(*scene.Polygon)
		require.True(t, ok, "expected a painted diamond for %s", id)
		require.Contains(t, diamond.Points, point, "transition misses the choice apex")
		return
	}
	var outer *scene.Ellipse
	for _, item := range items {
		if ring, ok := item.(*scene.Ellipse); ok && (outer == nil || ring.RX > outer.RX) {
			outer = ring
		}
	}
	require.NotNil(t, outer, "no painted circle for %s", id)
	require.Equal(t, outer.RX, outer.RY)
	dx, dy := int64(point.X)-int64(outer.CX), int64(point.Y)-int64(outer.CY)
	require.Equal(t, int64(outer.RX)*int64(outer.RX), dx*dx+dy*dy, "transition misses the outer circle of %s", id)
}

func TestStateFinalNoteAndDuplicateTransitionsSurvive(t *testing.T) {
	in := adaptState(t, "stateDiagram-v2\nA --> B: first\nA --> B: second\nnote left of A: old\nnote right of A: final\n", scene.ProfileCell)
	require.Len(t, in.Attachments, 1)
	require.Equal(t, "final", in.Boxes[in.Attachments[0].Note].Text)
	require.Len(t, in.Routes, 2)
	require.NotEqual(t, in.Routes[0].ID, in.Routes[1].ID)
}

func TestStateEmptyConcurrentRegionsKeepDeclarationOrder(t *testing.T) {
	in := adaptState(t, "stateDiagram-v2\nstate C {\n--\nA\n--\n}\n", scene.ProfileCell)
	require.Len(t, in.RegionSets, 1)
	require.Len(t, in.RegionSets[0].Regions, 3)
	for _, region := range in.RegionSets[0].Regions {
		parent := ""
		for _, box := range in.Boxes {
			if box.ID == in.Groups[region].ID {
				parent = box.Parent
			}
		}
		require.Equal(t, "C", parent)
	}
}
