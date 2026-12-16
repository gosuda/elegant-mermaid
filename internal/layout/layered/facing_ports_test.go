package layered

import (
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestRouteAlignsReachableRailsWithoutMergingHubPorts(t *testing.T) {
	for _, test := range []struct {
		name  string
		edges [][2]int32
		ports func(*Routing) []int32
	}{
		{"fan-in", [][2]int32{{1, 0}, {2, 0}, {1, 0}}, func(r *Routing) []int32 { return r.TargetX }},
		{"fan-out", [][2]int32{{0, 1}, {0, 2}, {0, 1}}, func(r *Routing) []int32 { return r.SourceX }},
	} {
		t.Run(test.name, func(t *testing.T) {
			p, layers := handProper(t, 3, test.edges)
			check := func(half int32) {
				t.Helper()
				for _, offset := range []int32{768, 700, 769, 100} {
					r, err := Route(p, layers, []int32{0, half - offset, half + offset})
					require.NoError(t, err)
					assertFanSpacing(t, test.ports(r), offset)
				}
			}
			check(0)
			for i := 1; i <= 2; i++ {
				p.Nodes[i].Dummy = true
				p.Nodes[i].Label = &EdgeLabel{W: 101, H: 1280}
				p.Nodes[i].W = 101
			}
			check(50)
		})
	}
}

func TestRouteIgnoresUnpaintedGuttersForExteriorLanes(t *testing.T) {
	params, err := DefaultParams(scene.ProfileVector)
	require.NoError(t, err)
	g := &Graph{Params: params, Nodes: []Node{
		{W: 2048, H: 1280}, {W: 2048, H: 1280, Decl: 1}, {W: 2048, H: 1280, Decl: 2},
	}, Edges: []Edge{
		{Tail: 0, Head: 1, MinLen: 1},
		{Tail: 1, Head: 2, MinLen: 1, Decl: 1},
		{Tail: 2, Head: 0, MinLen: 2, Decl: 2, Reversed: true, Label: &EdgeLabel{W: 1792, H: 1280}},
	}}
	p, err := Normalize(g, []int32{0, 1, 2})
	require.NoError(t, err)
	for _, gutter := range []int32{400, 512, 704} {
		r, err := Route(p, [][]int32{{0}, {3, 1}, {2}}, []int32{1024, 6144, 1024, gutter + 1024})
		require.NoError(t, err)
		require.Len(t, r.Reversed, 1)
		require.Equal(t, int32(2048/3), r.Reversed[0].SourceX, "a return starts at its default port")
		require.Equal(t, int32(2048/3), r.Reversed[0].TargetX, "a return ends at its default port")
	}
}

func assertFanSpacing(t *testing.T, ports []int32, offset int32) {
	t.Helper()
	require.Equal(t, ports[0], ports[2], "parallel edges share the same port")
	require.GreaterOrEqual(t, ports[1]-ports[0], int32(8*64))
	require.GreaterOrEqual(t, ports[0], int32(-768))
	require.LessOrEqual(t, ports[1], int32(768))
	if offset == 768 || offset == 700 {
		require.Equal(t, -offset, ports[0], "reachable left rail")
		require.Equal(t, offset, ports[1], "reachable right rail")
	}
}
