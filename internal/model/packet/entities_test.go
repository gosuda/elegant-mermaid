package packet

import (
	"testing"

	"github.com/stretchr/testify/require"
)

func TestLabelsDecodeEntities(t *testing.T) {
	m, ds := resolve("packet-beta\ntitle T #quot;itle #35;\naccTitle: A #35;cc\n0-3: \"F #35;irst #9829;\"\n4: \"S #quot;econd\"\n")
	require.Empty(t, ds)
	require.Equal(t, "T \"itle #", m.Title)
	require.Equal(t, "A #35;cc", m.AccTitle)
	require.Len(t, m.Fields, 2)
	require.Equal(t, "F #irst \u2665", m.Fields[0].Label)
	require.Equal(t, "S \"econd", m.Fields[1].Label)
	require.Len(t, m.Pieces, 2)
	require.Equal(t, "F #irst \u2665", m.Pieces[0].Label)
	require.Equal(t, "S \"econd", m.Pieces[1].Label)
}
