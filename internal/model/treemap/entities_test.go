package treemap

import (
	"testing"

	"github.com/stretchr/testify/require"
)

func TestLabelsDecodeEntities(t *testing.T) {
	m := resolve("treemap-beta\ntitle T #quot;itle #35;\naccTitle: A #35;cc\nclassDef mycls fill:#333;\n\"A #35;sec\"\n  \"B #quot;eaf #9829;\": 1:::mycls\n")
	require.Equal(t, "T \"itle #", m.Title)
	require.Equal(t, "A #35;cc", m.AccTitle)
	require.Len(t, m.Roots, 1)
	require.Equal(t, "A #sec", m.Roots[0].Name)
	require.Len(t, m.Roots[0].Children, 1)
	child := m.Roots[0].Children[0]
	require.Equal(t, "B \"eaf \u2665", child.Name)
	require.Equal(t, "mycls", child.Selector)
	require.Len(t, m.Classes, 1)
	require.Equal(t, "mycls", m.Classes[0].Name)
	require.Equal(t, []string{"fill:#333"}, m.Classes[0].Styles)
}
