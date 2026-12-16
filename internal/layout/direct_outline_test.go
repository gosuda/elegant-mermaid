package layout

import (
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestShortcutsPreservePaintedEllipseContacts(t *testing.T) {
	for _, direction := range []string{"TB", "BT", "RL", "LR"} {
		t.Run(direction, func(t *testing.T) {
			source := "usecase-beta\ndirection " + direction + "\nCheckout\nPayment\nApplyCoupon\nCheckout ..> : include Payment\nApplyCoupon ..> : extend Checkout\nApplyCoupon --|> Checkout\n"
			s := usecaseScene(t, source, scene.ProfileVector)
			require.Len(t, s.Routes, 3)
			plain := s.Routes[2]
			require.Equal(t, "ApplyCoupon", plain.From)
			require.Equal(t, "Checkout", plain.To)
			assertUnbent(t, plain)
			axes := map[string]scene.Axis{"TB": scene.AxisPlusY, "BT": scene.AxisMinusY, "LR": scene.AxisPlusX, "RL": scene.AxisMinusX}
			tip, wire := c4EdgeEnds(t, s, plain.ID)
			require.Equal(t, axes[direction], tip.Axis)
			assertUnbent(t, scene.Route{ID: plain.ID, Points: wire.Points})
			for _, r := range s.Routes {
				marker, line := c4EdgeEnds(t, s, r.ID)
				require.NotNil(t, line)
				require.GreaterOrEqual(t, len(line.Points), 2)
				first, last := line.Points[0], line.Points[len(line.Points)-1]
				require.True(t, onSymbolOutline(t, s, r.From, first))
				require.True(t, onSymbolOutline(t, s, r.To, last))
				require.Equal(t, last, marker.At, "detached marker on %s", r.ID)
			}
		})
	}
}
