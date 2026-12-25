package chart_test

import (
	"fmt"
	"strings"
	"testing"

	mermaid "github.com/gosuda/elegant-mermaid"
	"github.com/gosuda/elegant-mermaid/internal/layout"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

func markerSignature(p scene.Primitive) string {
	switch v := p.(type) {
	case *scene.Ellipse:
		return "circle"
	case *scene.Polygon:
		switch len(v.Points) {
		case 3:
			return "triangle"
		case 4:
			if v.Points[0].Y == v.Points[1].Y {
				return "square"
			}
			return "diamond"
		}
	}
	return ""
}

func layoutXYScene(t *testing.T, src string, profile scene.Profile) scene.Scene {
	t.Helper()
	d := layout.ParseDiagram([]byte(src))
	in, err := d.Input(profile, scene.Options{Profile: profile})
	if err != nil {
		t.Fatal(err)
	}
	s, _, err := layout.Layout(in)
	if err != nil {
		t.Fatal(err)
	}
	return s
}

func xyPlotAndSeries(s scene.Scene) (*scene.Group, map[string]*scene.Group) {
	var plotGroup *scene.Group
	seriesGroups := make(map[string]*scene.Group)
	for _, g := range s.Groups {
		if g.Role != scene.GroupRoleNode {
			continue
		}
		if g.Owner == "plot" {
			plotGroup = g
		} else {
			seriesGroups[g.Owner] = g
		}
	}
	return plotGroup, seriesGroups
}

func xyLegendPairs(t *testing.T, plotGroup *scene.Group) []string {
	t.Helper()
	var legendPairs []string
	for idx := 0; idx < len(plotGroup.Items); idx++ {
		path, ok := plotGroup.Items[idx].(*scene.Path)
		if !ok {
			continue
		}
		if idx+2 >= len(plotGroup.Items) {
			t.Fatalf("legend line %d missing point marker pair", len(legendPairs))
		}
		sig := markerSignature(plotGroup.Items[idx+2])
		if sig == "" {
			t.Fatalf("legend line %d missing marker shape", len(legendPairs))
		}
		legendPairs = append(legendPairs, fmt.Sprintf("%d:%s", path.Line, sig))
		idx += 2
	}
	if len(legendPairs) != 12 {
		t.Fatalf("expected 12 legend marker pairs, got %d", len(legendPairs))
	}
	return legendPairs
}

func xySeriesCombo(t *testing.T, g *scene.Group, owner string) string {
	t.Helper()
	if g == nil || len(g.Items) < 3 {
		t.Fatalf("series %s missing line or point markers", owner)
	}
	path, ok := g.Items[0].(*scene.Path)
	if !ok {
		t.Fatalf("series %s first item is not path", owner)
	}
	sig := markerSignature(g.Items[2])
	if sig == "" {
		t.Fatalf("series %s missing marker primitive", owner)
	}
	return fmt.Sprintf("%d:%s", path.Line, sig)
}

func assertXYSeriesMatchLegend(t *testing.T, seriesGroups map[string]*scene.Group, legendPairs []string) {
	t.Helper()
	seen := make(map[string]bool)
	for i := range 12 {
		owner := fmt.Sprintf("p%d", i)
		combo := xySeriesCombo(t, seriesGroups[owner], owner)
		if combo != legendPairs[i] {
			t.Fatalf("series %d trace combo %s != legend combo %s", i, combo, legendPairs[i])
		}
		if seen[combo] {
			t.Fatalf("duplicate dash+marker combination %s at series %d", combo, i)
		}
		seen[combo] = true
	}
}

func TestXYTwelveLineSeriesHaveDistinctDashAndMarkerPairs(t *testing.T) {
	var b strings.Builder
	b.WriteString("xychart\n  x-axis [a, b, c, d]\n  y-axis 0 --> 130\n")
	for i := range 12 {
		base := (i + 1) * 10
		fmt.Fprintf(&b, "  line \"S%d\" [%d, %d, %d, %d]\n", i+1, base, base+3, base+1, base+5)
	}
	s := layoutXYScene(t, b.String(), scene.ProfileVector)

	plotGroup, seriesGroups := xyPlotAndSeries(s)
	if plotGroup == nil {
		t.Fatal("missing plot group")
	}
	legendPairs := xyLegendPairs(t, plotGroup)
	assertXYSeriesMatchLegend(t, seriesGroups, legendPairs)
	if legendPairs[0] == legendPairs[6] {
		t.Fatalf("series 0 and series 6 must remain distinguishable in monochrome/fallback: %s", legendPairs[0])
	}
}

func xyOwnerGroup(s scene.Scene, owner string) *scene.Group {
	for _, g := range s.Groups {
		if g.Owner == owner {
			return g
		}
	}
	return nil
}

func assertXYCellProfileOmitsMarkers(t *testing.T) {
	t.Helper()
	cell := layoutXYScene(t, "xychart\n  x-axis [a, b, c]\n  line [10, 20, 15]\n", scene.ProfileCell)
	for _, g := range cell.Groups {
		if g.Owner == "p0" && len(g.Items) != 1 {
			t.Fatalf("cell profile must keep a single path item without vector markers, got %d", len(g.Items))
		}
	}
}

func assertXYSVGHasPlatedMarkers(t *testing.T) {
	t.Helper()
	doc := mermaid.Parse([]byte("xychart\n  x-axis [a, b, c, d, e, f, g]\n  line [10, 50, 20, 60, 30, 70, 40]\n  line [70, 20, 60, 10, 50, 30, 65]\n"))
	svgBytes, err := mermaid.RenderSVG(t.Context(), doc, mermaid.SVGOptions{})
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(string(svgBytes), "emd-s-plate") || !strings.Contains(string(svgBytes), "<ellipse") {
		t.Fatalf("expected XY line SVG to contain plated point markers:\n%s", svgBytes)
	}
}

func TestXYSinglePointGapsHiddenLegendAndCellStability(t *testing.T) {
	singleAndHidden := "---\nconfig:\n  xyChart:\n    width: 300\n    height: 180\n---\nxychart\n  x-axis [0, 10]\n  y-axis 0 --> 20\n  line [10]\n"
	s := layoutXYScene(t, singleAndHidden, scene.ProfileVector)
	p0 := xyOwnerGroup(s, "p0")
	if p0 == nil || len(p0.Items) != 3 {
		t.Fatalf("expected 1 path + 2 marker items for single-point series, got %+v", p0)
	}
	assertXYCellProfileOmitsMarkers(t)
	assertXYSVGHasPlatedMarkers(t)
}
