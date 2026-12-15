package chart_test

import (
	"errors"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/gosuda/elegant-mermaid/internal/cells"
	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/layout"
	"github.com/gosuda/elegant-mermaid/internal/layout/chart"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

func sankeyFiles(t *testing.T) []string {
	t.Helper()
	paths, err := filepath.Glob(filepath.Join("..", "..", "..", "corpus", "sankey", "*", "*.mmd"))
	require.NoError(t, err)
	require.NotEmpty(t, paths)
	slices.Sort(paths)
	return paths
}

func sankeyScene(t *testing.T, source string) scene.Scene {
	t.Helper()
	s, err := sankeyLayout(source)
	require.NoError(t, err)
	return s
}

func sankeyLayout(source string) (scene.Scene, error) {
	d := layout.ParseDiagram([]byte(source))
	if len(d.Diagnostics) != 0 {
		return scene.Scene{}, errors.New(d.Diagnostics[0].Message)
	}
	return inputAndLayout(d)
}

func sankeyBoxByID(s scene.Scene, id string) geom.Rect {
	for _, b := range s.Boxes {
		if b.ID == id {
			return b.Rect
		}
	}
	return geom.Rect{}
}

func TestSankeySingleLinkMatchesHandArithmetic(t *testing.T) {
	s := sankeyScene(t, "sankey\na,b,10\n")
	require.Equal(t, geom.Size{W: 38400, H: 25600}, s.Canvas)
	require.Equal(t, geom.Rect{X: 0, Y: 0, W: 640, H: 25599}, sankeyBoxByID(s, "n0"))
	require.Equal(t, geom.Rect{X: 37760, Y: 0, W: 640, H: 25599}, sankeyBoxByID(s, "n1"))
	require.Equal(t, []geom.Point{{X: 640, Y: 12799}, {X: 37760, Y: 12799}}, s.Routes[0].Points)
	require.Equal(t, []string{"a", "10"}, s.Labels[0].Lines)
	require.Equal(t, "a<br>10", s.Labels[0].Text)
	assertSankeyRibbons(t, s)
	width := sankeyLinkPath(t, s, "l0").Width.Units
	require.EqualValues(t, sankeyBoxByID(s, "n0").H, width)
	require.True(t, width%2 == 1)
}

func TestSankeyValuesAndPaddingFollowShowValues(t *testing.T) {
	plain := sankeyScene(t, "---\nconfig:\n  sankey:\n    showValues: false\n---\nsankey\na,b,1.234\na,c,2\n")
	require.Equal(t, "a", plain.Labels[0].Text)
	shown := sankeyScene(t, "sankey\na,b,1.234\na,c,2\n")
	require.Equal(t, "a<br>3.23", shown.Labels[0].Text)
	require.Equal(t, "b<br>1.23", shown.Labels[1].Text)
	gap := func(s scene.Scene) int32 {
		return sankeyBoxByID(s, "n2").Y - (sankeyBoxByID(s, "n1").Y + sankeyBoxByID(s, "n1").H)
	}
	require.Equal(t, int32(768), gap(plain))
	require.Equal(t, int32(1728), gap(shown))
	assertSankeyRibbons(t, plain)
}

func TestSankeyConfiguredCanvas(t *testing.T) {
	s := sankeyScene(t, "---\nconfig:\n  sankey:\n    width: 410\n    height: 200\n---\nsankey\na,b,1\n")
	require.Equal(t, geom.Size{W: 410 * 64, H: 200 * 64}, s.Canvas)
}

func TestSankeyAlignmentPlacesSourcesLikeD3(t *testing.T) {
	body := "sankey\na,b,1\nb,c,1\nx,c,1\n"
	layerOfX := func(config string) int32 {
		text := body
		if config != "" {
			text = "---\nconfig:\n  sankey:\n    nodeAlignment: " + config + "\n---\n" + body
		}
		s := sankeyScene(t, text)
		return sankeyBoxByID(s, "n3").X
	}
	first := layerOfX("")
	require.Equal(t, int32(0), first)
	require.Equal(t, int32(0), layerOfX("left"))
	middle := layerOfX("right")
	require.Greater(t, middle, int32(0))
	require.Equal(t, middle, layerOfX("center"))
}

func TestSankeyRejectsValuesTheLayoutCannotPlace(t *testing.T) {
	for source, want := range map[string]string{
		"sankey\na,b,x\n":      "no finite value",
		"sankey\na,b,-1\n":     "negative value",
		"sankey\na,b,1\nb,a,1": "circular link",
		"sankey\na,a,1\n":      "circular link",
	} {
		_, err := sankeyLayout(source)
		require.Error(t, err, source)
		require.Contains(t, err.Error(), want, source)
	}
	_, err := sankeyLayout("sankey\na,b,3000000\n")
	require.ErrorIs(t, err, chart.ErrOverflow)
}

func TestSankeyZeroValuesLayOutWithoutHeight(t *testing.T) {
	s := sankeyScene(t, "sankey\na,b,0\n")
	require.Equal(t, int32(0), sankeyBoxByID(s, "n0").H)
	clause, failed, err := s.Validate()
	require.NoError(t, err)
	require.False(t, failed, clause.Message)
	assertSankeyRibbons(t, s)
}

func TestSankeyNarrowCanvasTranslatesCompleteScene(t *testing.T) {
	s := sankeyScene(t, "---\nconfig:\n  sankey:\n    width: 1\n---\nsankey\na,b,10\n")
	require.Equal(t, int32(576), sankeyBoxByID(s, "n0").X)
	require.Equal(t, int32(0), sankeyBoxByID(s, "n1").X)
	require.Equal(t, int32(1216), s.Routes[0].Points[0].X)
	require.Equal(t, int32(0), s.Routes[0].Points[1].X)
	clause, failed, err := s.Validate()
	require.NoError(t, err)
	require.False(t, failed, clause.Message)
	assertNonNegative(t, "width: 1", s)
	for _, group := range s.Groups {
		if group.Role != scene.GroupRoleNode {
			continue
		}
		item, ok := group.Items[0].(*scene.Rect)
		require.True(t, ok)
		require.Equal(t, sankeyBoxByID(s, group.Owner), item.Rect)
	}
	assertSankeyRibbons(t, s)
}

func TestSankeyLinkRibbonsCoverRoutesAndNodeFaces(t *testing.T) {
	for name, source := range map[string]string{
		"single": "sankey\na,b,10\n",
		"zero":   "sankey\na,b,0\n",
		"branch": "sankey\na,b,1.234\na,c,2\nb,c,3\n",
		"narrow": "---\nconfig:\n  sankey:\n    width: 1\n---\nsankey\na,b,10\n",
	} {
		t.Run(name, func(t *testing.T) { assertSankeyRibbons(t, sankeyScene(t, source)) })
	}
}

func TestSankeyCorpusInvariants(t *testing.T) {
	for _, path := range sankeyFiles(t) {
		data, err := os.ReadFile(path)
		require.NoError(t, err)
		s := sankeyScene(t, string(data))
		clause, failed, err := s.Validate()
		require.NoError(t, err, path)
		require.False(t, failed, "%s: %s", path, clause.Message)
		assertNonNegative(t, path, s)
		assertColumnsSeparated(t, path, s)
		assertLinkWidthsFit(t, path, s)
		assertSankeyLabelsClear(t, path, s)
		assertSankeyRibbons(t, s)
	}
}

func TestSankeyCrowdedLabelsClearNodesAndKeepContent(t *testing.T) {
	for _, tc := range []struct {
		name, config, stage, amount, want string
	}{
		{"soft wrap", "width: 300", "Regional distribution network", "42", "Regional distribution network<br>42"},
		{"hidden values", "width: 240\n    showValues: false", "Primary electricity supply", "42", "Primary electricity supply"},
		{"reversed columns", "width: 1", "International transit", "42", "International transit<br>42"},
		{"wide amount", "width: 114", "Escrow", "98765.43", "Escrow<br>98765.43"},
		{"mixed scripts", "width: 172", "Tokyo &#26481;&#20140; transit", "42", "Tokyo 東京 transit<br>42"},
		{"space with accent", "width: 134", "Cloud &#769;offset", "42", "Cloud \u0301offset<br>42"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			source := "---\nconfig:\n  sankey:\n    " + tc.config + "\n---\nsankey\n" +
				"Incoming," + tc.stage + "," + tc.amount + "\n" + tc.stage + ",Delivered," + tc.amount + "\n"
			s := sankeyScene(t, source)
			require.Len(t, s.Labels, 3)
			assertNonNegative(t, tc.name, s)
			assertSankeyLabelsClear(t, tc.name, s)
			label := s.Labels[1]
			require.Equal(t, tc.want, label.Text)
			if _, value, shown := strings.Cut(tc.want, "<br>"); shown {
				require.Equal(t, value, label.Lines[len(label.Lines)-1])
			}
			result, err := cells.Render(s, cells.Options{})
			require.NoError(t, err)
			require.Zero(t, result.RefusedClusters)
		})
	}
}

func TestSankeyNarrowLettersDoNotEraseABar(t *testing.T) {
	s := sankeyScene(t, "---\nconfig:\n  sankey:\n    width: 610\n---\nsankey\nA,B,1\nB,iiiiiiiiiiiiiiiiii,1\niiiiiiiiiiiiiiiiii,D,0\nD,E,0\nE,MMMMMMMMMMMMMM,0\n")
	out, err := cells.Render(s, cells.Options{})
	require.NoError(t, err)
	require.Zero(t, out.RefusedClusters)
	require.Equal(t, 18, strings.Count(string(out.Text), "i"))
	bar := sankeyBoxByID(s, "n1")
	column := (bar.X + bar.W/2) / 512
	for row := range strings.SplitSeq(string(out.Text), "\n") {
		if strings.ContainsRune(row, 'i') {
			require.NotEqual(t, 'i', []rune(row)[column], "narrow i glyphs erased the B bar")
		}
	}
}

func TestSankeyRestoresWholeNamesInOpenRows(t *testing.T) {
	data, err := os.ReadFile(filepath.Join("..", "..", "..", "corpus", "sankey", "mermaid", "sankey~0001.mmd"))
	require.NoError(t, err)
	s := sankeyScene(t, string(data))
	assertSankeyLabelsClear(t, "energy", s)
	texts := textContents(s)
	for _, name := range []string{"Thermal generation", "Electricity grid", "Bio-conversion", "H2 conversion"} {
		require.True(t, texts[name], "%s should fit beside its node without a word split", name)
	}
}

func TestSankeyOutsideLabelsLeadBackToTheirNodes(t *testing.T) {
	s := sankeyScene(t, "---\nconfig:\n  sankey:\n    width: 214\n---\nsankey\nReceipts,Escrow,98765.43\nEscrow,Transfer,98765.43\nTransfer,Settlement,98765.43\nSettlement,Payments,98765.43\n")
	require.Len(t, s.Routes, 4)
	require.Len(t, s.Labels, 5)
	require.Equal(t, scene.GroupRoleDecor, s.Groups[0].Role)
	guides := s.Groups[0].Items
	require.Len(t, guides, len(s.Labels))
	for i, label := range s.Labels {
		node := sankeyBoxByID(s, label.Owner)
		line, ok := guides[i].(*scene.Polyline)
		require.True(t, ok, label.ID)
		require.Len(t, line.Points, 2)
		face, tip := line.Points[0], line.Points[1]
		require.Equal(t, node.Y+node.H/2, face.Y)
		require.Equal(t, label.Rect.Y+label.Rect.H/2, tip.Y)
		if label.Rect.X > node.X {
			require.Equal(t, node.X+node.W, face.X)
			require.Greater(t, tip.X, face.X)
			require.Less(t, tip.X, label.Rect.X)
		} else {
			require.Equal(t, node.X, face.X)
			require.Less(t, tip.X, face.X)
			require.Greater(t, tip.X, label.Rect.X+label.Rect.W)
		}
	}
}

func assertNonNegative(t *testing.T, path string, s scene.Scene) {
	t.Helper()
	for _, b := range s.Boxes {
		require.GreaterOrEqual(t, b.Rect.X, int32(0), path)
		require.GreaterOrEqual(t, b.Rect.Y, int32(0), path)
	}
	for _, l := range s.Labels {
		require.GreaterOrEqual(t, l.Rect.X, int32(0), path)
		require.GreaterOrEqual(t, l.Rect.Y, int32(0), path)
		require.LessOrEqual(t, l.Rect.X+l.Rect.W, s.Canvas.W, path)
		require.LessOrEqual(t, l.Rect.Y+l.Rect.H, s.Canvas.H, path)
	}
}

func sankeyPositiveOverlap(a, b geom.Rect) bool {
	return min(int64(a.X)+int64(a.W), int64(b.X)+int64(b.W)) > max(int64(a.X), int64(b.X)) &&
		min(int64(a.Y)+int64(a.H), int64(b.Y)+int64(b.H)) > max(int64(a.Y), int64(b.Y))
}

func assertSankeyLabelsClear(t *testing.T, where string, s scene.Scene) {
	t.Helper()
	texts := textContents(s)
	for i, label := range s.Labels {
		for _, b := range s.Boxes {
			require.False(t, sankeyPositiveOverlap(label.Rect, b.Rect), "%s label %s covers node %s", where, label.ID, b.ID)
		}
		for _, other := range s.Labels[:i] {
			require.False(t, sankeyPositiveOverlap(label.Rect, other.Rect), "%s labels %s and %s overlap", where, label.ID, other.ID)
		}
		require.NotEmpty(t, label.Lines, "%s: %s", where, label.ID)
		require.True(t, texts[strings.Join(label.Lines, "\n")], "%s: missing rendered label %s", where, label.ID)
		remaining := label.Text
		for _, line := range label.Lines {
			rest, ok := strings.CutPrefix(remaining, line)
			if !ok {
				rest, ok = strings.CutPrefix(strings.TrimLeft(remaining, " "), line)
			}
			require.True(t, ok, "%s: unexpected line %q in %s", where, line, label.Text)
			remaining = strings.TrimPrefix(rest, "<br>")
		}
		require.Empty(t, remaining, "%s: lost text in %s", where, label.ID)
	}
}

func assertColumnsSeparated(t *testing.T, path string, s scene.Scene) {
	t.Helper()
	columns := map[int32][]geom.Rect{}
	for _, b := range s.Boxes {
		columns[b.Rect.X] = append(columns[b.Rect.X], b.Rect)
	}
	for x, column := range columns {
		slices.SortFunc(column, func(a, b geom.Rect) int { return int(a.Y - b.Y) })
		for i := 1; i < len(column); i++ {
			prev := column[i-1]
			require.GreaterOrEqual(t, column[i].Y-(prev.Y+prev.H), int32(0), "%s column %d", path, x)
		}
	}
}

func assertLinkWidthsFit(t *testing.T, path string, s scene.Scene) {
	t.Helper()
	out, in := map[string]int64{}, map[string]int64{}
	for _, g := range s.Groups {
		if g.Role != scene.GroupRoleEdge {
			continue
		}
		route := routeByID(s, g.Owner)
		width := int64(g.Items[0].(*scene.Path).Width.Units)
		out[route.From] += width
		in[route.To] += width
	}
	for _, b := range s.Boxes {
		require.LessOrEqual(t, out[b.ID], int64(b.Rect.H), "%s %s outgoing", path, b.ID)
		require.LessOrEqual(t, in[b.ID], int64(b.Rect.H), "%s %s incoming", path, b.ID)
	}
}

func sankeyLinkPath(t *testing.T, s scene.Scene, owner string) *scene.Path {
	t.Helper()
	for _, g := range s.Groups {
		if g.Role != scene.GroupRoleEdge || g.Owner != owner {
			continue
		}
		path, ok := g.Items[0].(*scene.Path)
		require.True(t, ok, "%s", owner)
		return path
	}
	t.Fatalf("no link path %s", owner)
	return nil
}

func assertSankeyRibbons(t *testing.T, s scene.Scene) {
	t.Helper()
	for _, g := range s.Groups {
		if g.Role != scene.GroupRoleEdge {
			continue
		}
		route := routeByID(s, g.Owner)
		require.Len(t, route.Points, 2, g.Owner)
		path := sankeyLinkPath(t, s, g.Owner)
		require.Equal(t, "series-flow", path.Style, g.Owner)
		require.Equal(t, scene.WidthUnits, path.Width.Kind, g.Owner)
		width := int64(path.Width.Units)
		require.GreaterOrEqual(t, width, int64(0), g.Owner)
		half := geom.FloorDiv(width, 2)
		require.Len(t, path.Commands, 5, g.Owner)
		move, ok := path.Commands[0].(*scene.MoveTo)
		require.True(t, ok, g.Owner)
		top, ok := path.Commands[1].(*scene.CubicTo)
		require.True(t, ok, g.Owner)
		line, ok := path.Commands[2].(*scene.LineTo)
		require.True(t, ok, g.Owner)
		bottom, ok := path.Commands[3].(*scene.CubicTo)
		require.True(t, ok, g.Owner)
		_, ok = path.Commands[4].(*scene.ClosePath)
		require.True(t, ok, g.Owner)
		from, to := route.Points[0], route.Points[1]
		require.Equal(t, int64(from.Y), int64(move.P.Y)+half, g.Owner)
		require.Equal(t, int64(to.Y), int64(top.P.Y)+half, g.Owner)
		source, target := sankeyBoxByID(s, route.From), sankeyBoxByID(s, route.To)
		require.Equal(t, int64(source.X)+int64(source.W), int64(move.P.X), g.Owner)
		require.Equal(t, int64(source.X)+int64(source.W), int64(bottom.P.X), g.Owner)
		require.Equal(t, int64(target.X), int64(top.P.X), g.Owner)
		require.Equal(t, int64(target.X), int64(line.P.X), g.Owner)
		require.GreaterOrEqual(t, int64(move.P.Y), int64(source.Y), g.Owner)
		require.LessOrEqual(t, int64(bottom.P.Y), int64(source.Y)+int64(source.H), g.Owner)
		require.GreaterOrEqual(t, int64(top.P.Y), int64(target.Y), g.Owner)
		require.LessOrEqual(t, int64(line.P.Y), int64(target.Y)+int64(target.H), g.Owner)
		mid := int32(geom.FloorDiv(int64(from.X)+int64(to.X), 2))
		topFrom := geom.Point{X: from.X, Y: int32(int64(from.Y) - half)}
		topTo := geom.Point{X: to.X, Y: int32(int64(to.Y) - half)}
		bottomTo := geom.Point{X: to.X, Y: int32(int64(to.Y) - half + width)}
		bottomFrom := geom.Point{X: from.X, Y: int32(int64(from.Y) - half + width)}
		require.Equal(t, &scene.MoveTo{P: topFrom}, path.Commands[0], g.Owner)
		require.Equal(t, &scene.CubicTo{C1: geom.Point{X: mid, Y: topFrom.Y}, C2: geom.Point{X: mid, Y: topTo.Y}, P: topTo}, path.Commands[1], g.Owner)
		require.Equal(t, &scene.LineTo{P: bottomTo}, path.Commands[2], g.Owner)
		require.Equal(t, &scene.CubicTo{C1: geom.Point{X: mid, Y: bottomTo.Y}, C2: geom.Point{X: mid, Y: bottomFrom.Y}, P: bottomFrom}, path.Commands[3], g.Owner)
		require.Equal(t, &scene.ClosePath{}, path.Commands[4], g.Owner)
	}
}

func routeByID(s scene.Scene, id string) scene.Route {
	for _, r := range s.Routes {
		if r.ID == id {
			return r
		}
	}
	return scene.Route{}
}

func TestSankeyCorpusRendersEveryLabel(t *testing.T) {
	for _, path := range sankeyFiles(t) {
		data, err := os.ReadFile(path)
		require.NoError(t, err)
		result, err := cells.Render(sankeyScene(t, string(data)), cells.Options{})
		require.NoError(t, err, path)
		require.Zero(t, result.RefusedClusters, path)
	}
}

func TestSankeyEveryNodeHasASeries(t *testing.T) {
	for _, path := range sankeyFiles(t) {
		data, err := os.ReadFile(path)
		require.NoError(t, err)
		s := sankeyScene(t, string(data))
		used := usedSeries(s)
		for i := range s.Boxes {
			require.True(t, used[uint8(i%12)], "%s node %d has no series fill", path, i)
		}
	}
}
