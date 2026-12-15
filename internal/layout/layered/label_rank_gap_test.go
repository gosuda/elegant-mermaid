package layered

import (
	"reflect"
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/scene"
)

func labelChain(t *testing.T, label bool) routedCase {
	t.Helper()
	params, err := DefaultParams(scene.ProfileVector)
	if err != nil {
		t.Fatal(err)
	}
	g := &Graph{Params: params}
	g.Nodes = []Node{{Decl: 0, W: 2048, H: 1280}, {Decl: 1, W: 2048, H: 1280}}
	g.Edges = []Edge{{Tail: 0, Head: 1, Decl: 0, MinLen: 2}}
	rank, err := Rank(g)
	if err != nil {
		t.Fatal(err)
	}
	p, err := Normalize(g, rank)
	if err != nil {
		t.Fatal(err)
	}
	layers := [][]int32{{0}, {2}, {1}}
	if label {
		p.Nodes[2].Label = &EdgeLabel{W: 1024, H: 1280}
		p.Nodes[2].W, p.Nodes[2].H = 1024, 1280
	}
	return routeCase(t, p, layers)
}

func TestLabelRankHalvesRankGap(t *testing.T) {
	c := labelChain(t, true)
	if got := c.top; !reflect.DeepEqual(got, []int32{0, 2816, 5632}) {
		t.Fatal("an aligned label uses half the rank gap without routing slots", got)
	}
	for _, point := range c.routes[0].Points {
		if point.X != c.x[2]-c.p.Nodes[2].W/2 {
			t.Fatalf("edge bends away from the label gutter: %v", c.routes[0].Points)
		}
	}
	if got := labelChain(t, false).top; !reflect.DeepEqual(got, []int32{0, 4352, 7424}) {
		t.Fatal("a dummy-only rank keeps the full rank_gap", got)
	}
}

func TestRealNodeKeepsFullRankGap(t *testing.T) {
	p, layers := handProper(t, 3, [][2]int32{{0, 1}, {1, 2}, {0, 2}})
	for _, v := range layers[1] {
		if p.Nodes[v].Dummy {
			p.Nodes[v].Label = &EdgeLabel{W: 1024, H: 1280}
			p.Nodes[v].W, p.Nodes[v].H = 1024, 1280
		}
	}
	if got := routeCase(t, p, layers).top; got[1] != p.Nodes[0].H+p.RankGap {
		t.Fatal("a rank that holds a real node is not a label rank", got)
	}
}

func TestRankGapSharesSpaceWithSlots(t *testing.T) {
	for _, profile := range []scene.Profile{scene.ProfileCell, scene.ProfileVector} {
		params, err := DefaultParams(profile)
		if err != nil {
			t.Fatal(err)
		}
		half := (params.RankGap + 1) / 2
		p, layers := handProper(t, 2, [][2]int32{{0, 1}})
		p.Params = params
		for slots := int32(0); slots <= 5; slots++ {
			r := &Routing{Gaps: []RoutingGap{{Slots: slots}}}
			_, top, err := RankCoords(p, layers, r)
			if err != nil {
				t.Fatal(err)
			}
			gap := top[1] - p.Nodes[0].H
			residual := gap - slots*params.Slot
			if gap < params.RankGap || residual < half || (gap > params.RankGap && residual > half) {
				t.Fatalf("%s: %d slots leave gap %d, residual %d", profile, slots, gap, residual)
			}
		}
	}
}

func TestHalfGapKeepsProfileSlotLinesAboveNextRank(t *testing.T) {
	for _, profile := range []scene.Profile{scene.ProfileVector, scene.ProfileCell} {
		params, err := DefaultParams(profile)
		if err != nil {
			t.Fatal(err)
		}
		if params.Slot/2 >= (params.RankGap+1)/2 {
			t.Fatal("slot lines must stay above the next rank top", profile, params)
		}
	}
}

func labelEveryChain(p *Proper) {
	for _, chain := range p.Chains {
		if len(chain) >= 3 {
			v := chain[(len(chain)-1)/2]
			p.Nodes[v].Label = &EdgeLabel{W: 1024, H: 1280}
			p.Nodes[v].W, p.Nodes[v].H = 1024, 1280
		}
	}
}

func TestHalfGapKeepsSlotLinesAboveNextRank(t *testing.T) {
	for i := range 100 {
		p, layers := coordinateCase(t, i)
		labelEveryChain(p)
		c := routeCase(t, p, layers)
		checkBands(t, c)
		heights := rankHeights(p, layers)
		for k, gap := range c.r.Gaps {
			line := c.top[k] + heights[k] + p.Slot*gap.Slots + p.Slot/2
			if gap.Slots > 0 && line >= c.top[k+1] {
				t.Fatal("slot line below the next rank top", i, k, line, c.top[k+1])
			}
		}
	}
}
