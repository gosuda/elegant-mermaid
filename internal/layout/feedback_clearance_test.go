package layout

import (
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestFlowchartInterleavedReturnsKeepArrowsAndClearTheChain(t *testing.T) {
	for _, direction := range []string{"TB", "BT", "LR", "RL"} {
		for name, returns := range map[string]string{
			"plain": "D --> B\nC --> A\n",
			"named": "D -->|to-b| B\nC -->|to-a| A\n",
		} {
			t.Run(direction+"/"+name, func(t *testing.T) {
				src := "flowchart " + direction + "\nA --> B\nB --> C\nC --> D\n" + returns
				diagram := ParseDiagram([]byte(src))
				require.Empty(t, diagram.Diagnostics)
				in, err := diagram.Input(scene.ProfileVector, scene.Options{})
				require.NoError(t, err)
				s := step14Scene(t, in)
				require.Len(t, s.Routes, 5)
				for i, route := range s.Routes {
					assertFeedbackArrow(t, s, route, in.Routes[i])
				}
				metrics, err := scene.MeasureMetrics(&s.Dump, 0)
				require.NoError(t, err)
				require.True(t, metrics.HardOK)
				require.Zero(t, metrics.Crossings, "the two triangles can use opposite sides of B to C")
			})
		}
	}
}

func assertFeedbackArrow(t *testing.T, s scene.Scene, route scene.Route, authored Route) {
	t.Helper()
	require.Equal(t, authored.ID, route.ID)
	require.Equal(t, authored.From, route.From)
	require.Equal(t, authored.To, route.To)
	require.GreaterOrEqual(t, len(route.Points), 2)
	var markers int
	var wire bool
	for _, group := range s.Groups {
		if group.Role != scene.GroupRoleEdge || group.Owner != route.ID {
			continue
		}
		for _, item := range group.Items {
			switch shape := item.(type) {
			case *scene.Polyline:
				require.Equal(t, route.Points, shape.Points)
				wire = true
			case *scene.MarkerRef:
				require.Equal(t, route.Points[len(route.Points)-1], shape.At)
				require.Equal(t, authored.MarkerEnd, shape.Marker)
				markers++
			}
		}
	}
	require.True(t, wire)
	require.Equal(t, 1, markers)
}
