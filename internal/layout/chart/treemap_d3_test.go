package chart_test

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/gosuda/elegant-mermaid/internal/layout"
	"github.com/gosuda/elegant-mermaid/internal/layout/chart"
	sankeymodel "github.com/gosuda/elegant-mermaid/internal/model/sankey"
	treemapmodel "github.com/gosuda/elegant-mermaid/internal/model/treemap"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/gosuda/elegant-mermaid/internal/syntax"
	sankeyparser "github.com/gosuda/elegant-mermaid/internal/syntax/sankey"
	treemapparser "github.com/gosuda/elegant-mermaid/internal/syntax/treemap"
)

const d3Tolerance = 64

type d3Node struct {
	ID       string    `json:"id"`
	Value    *float64  `json:"value,omitempty"`
	Children []*d3Node `json:"children,omitempty"`
}

type d3SankeyNode struct {
	ID string `json:"id"`
}

type d3SankeyLink struct {
	Source string  `json:"source"`
	Target string  `json:"target"`
	Value  float64 `json:"value"`
}

type d3Rect [4]int64

type d3Exception struct {
	Path string
	KeyA string
	KeyB string
}

type dumpedLayout struct {
	Boxes []dumpedBox `json:"boxes"`
}

type dumpedBox struct {
	ID string `json:"id"`
	X  int64  `json:"x"`
	Y  int64  `json:"y"`
	W  int64  `json:"w"`
	H  int64  `json:"h"`
}

func resolveD3Oracle(repoRoot string, lookPath func(string) (string, error)) (string, error) {
	if _, err := lookPath("node"); err != nil {
		return "", fmt.Errorf("node is not installed: %w", err)
	}
	script, err := filepath.Abs(filepath.Join(repoRoot, "tools", "upstream-oracle", "d3.mjs"))
	if err != nil {
		return "", err
	}
	if _, err := os.Stat(script); err != nil {
		return "", fmt.Errorf("missing d3 oracle script %s: %w", script, err)
	}
	for _, pkg := range []string{"d3-hierarchy", "d3-sankey"} {
		mod := filepath.Join(filepath.Dir(script), "node_modules", pkg)
		if _, err := os.Stat(mod); err != nil {
			return "", fmt.Errorf("tools/upstream-oracle has no installed %s: %w", pkg, err)
		}
	}
	return script, nil
}

func d3Script(t *testing.T) string {
	t.Helper()
	repoRoot := filepath.Join("..", "..", "..")
	script, err := resolveD3Oracle(repoRoot, exec.LookPath)
	if err == nil {
		return script
	}
	if os.Getenv("EMD_REQUIRE_D3") == "1" {
		t.Fatalf("d3-check missing dependency: %v", err)
	}
	t.Skip(err.Error())
	return ""
}

func loadD3Exceptions(repoRoot string) (map[string]d3Exception, error) {
	out := make(map[string]d3Exception)
	data, err := os.ReadFile(filepath.Join(repoRoot, "corpus", "d3-check-exceptions.txt"))
	if errors.Is(err, os.ErrNotExist) {
		return out, nil
	}
	if err != nil {
		return nil, err
	}
	for lineNo, raw := range strings.Split(string(data), "\n") {
		line := strings.TrimSpace(raw)
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		fields := strings.Fields(line)
		if len(fields) < 3 {
			return nil, fmt.Errorf("corpus/d3-check-exceptions.txt:%d: expected <path> <keyA> <keyB>", lineNo+1)
		}
		out[fields[0]] = d3Exception{Path: fields[0], KeyA: fields[1], KeyB: fields[2]}
	}
	return out, nil
}

func checkD3CoordinateDelta(path, id string, coord int, got, want d3Rect) (int64, error) {
	delta := absDiff(got[coord], want[coord])
	if delta > d3Tolerance {
		return delta, fmt.Errorf("%s %s coordinate %d exceeds %d units (delta %d): ours %v d3 %v", path, id, coord, d3Tolerance, delta, got, want)
	}
	return delta, nil
}

func assertD3RectWithinTolerance(t *testing.T, rel, id string, got, want d3Rect) int64 {
	t.Helper()
	var worst int64
	for i := range got {
		delta, err := checkD3CoordinateDelta(rel, id, i, got, want)
		require.NoError(t, err)
		worst = max(worst, delta)
	}
	return worst
}

func resolveVectorBoxes(t *testing.T, path string, data []byte, fallback func() []dumpedBox) []dumpedBox {
	t.Helper()
	bin := os.Getenv("EMD_BIN")
	if bin == "" {
		candidate := filepath.Join("..", "..", "..", "bin", "emd-go")
		if info, err := os.Stat(candidate); err == nil && !info.IsDir() {
			bin = candidate
		}
	}
	if bin == "" {
		return fallback()
	}
	out, err := exec.Command(bin, "layout", "--profile", "vector", path).Output()
	require.NoError(t, err, "emd-go layout --profile vector %s", path)
	var dump dumpedLayout
	require.NoError(t, json.Unmarshal(out, &dump))
	_ = data
	return dump.Boxes
}

func sceneToDumpedBoxes(s scene.Scene) []dumpedBox {
	out := make([]dumpedBox, len(s.Boxes))
	for i, b := range s.Boxes {
		out[i] = dumpedBox{ID: b.ID, X: int64(b.Rect.X), Y: int64(b.Rect.Y), W: int64(b.Rect.W), H: int64(b.Rect.H)}
	}
	return out
}

func findDumpedBox(t *testing.T, boxes []dumpedBox, id string) dumpedBox {
	t.Helper()
	for _, b := range boxes {
		if b.ID == id {
			return b
		}
	}
	t.Fatalf("missing box %s", id)
	return dumpedBox{}
}

func valueSum(n *treemapmodel.Node) int64 {
	if len(n.Children) == 0 {
		return n.Value
	}
	var total int64
	for _, c := range n.Children {
		total += valueSum(c)
	}
	return total
}

func byValueThenDeclaration(a, b *treemapmodel.Node) int {
	sa, sb := valueSum(a), valueSum(b)
	switch {
	case sa > sb:
		return -1
	case sa < sb:
		return 1
	}
	return a.Index - b.Index
}

func d3Children(nodes []*treemapmodel.Node, ids map[*treemapmodel.Node]string) []*d3Node {
	sorted := slices.Clone(nodes)
	slices.SortStableFunc(sorted, byValueThenDeclaration)
	out := make([]*d3Node, len(sorted))
	for i, n := range sorted {
		out[i] = &d3Node{ID: ids[n], Children: d3Children(n.Children, ids)}
		if len(n.Children) == 0 {
			v := float64(n.Value)
			out[i].Value = &v
		}
	}
	return out
}

func preorderIDs(roots []*treemapmodel.Node) map[*treemapmodel.Node]string {
	ids := map[*treemapmodel.Node]string{}
	var walk func(n *treemapmodel.Node)
	walk = func(n *treemapmodel.Node) {
		ids[n] = "n" + strconv.Itoa(len(ids))
		for _, c := range n.Children {
			walk(c)
		}
	}
	for _, r := range roots {
		walk(r)
	}
	return ids
}

func runD3Kind(t *testing.T, script, kind string, description any) map[string]d3Rect {
	t.Helper()
	payload, err := json.Marshal(description)
	require.NoError(t, err)
	file := filepath.Join(t.TempDir(), kind+".json")
	require.NoError(t, os.WriteFile(file, payload, 0o600))
	out, err := exec.Command("node", script, kind, file).CombinedOutput()
	require.NoError(t, err, "%s", string(out))
	rects := map[string]d3Rect{}
	trimmed := strings.TrimSpace(string(out))
	if trimmed == "" {
		return rects
	}
	for line := range strings.SplitSeq(trimmed, "\n") {
		fields := strings.Fields(line)
		require.Len(t, fields, 5, line)
		var r d3Rect
		for i := range r {
			r[i], err = strconv.ParseInt(fields[i+1], 10, 64)
			require.NoError(t, err)
		}
		rects[fields[0]] = r
	}
	return rects
}

func hasConfigKey(m *treemapmodel.Model, key string) bool {
	return slices.ContainsFunc(m.Config, func(c treemapmodel.ConfigEntry) bool { return c.Key == key })
}

func absDiff(a, b int64) int64 {
	if a < b {
		return b - a
	}
	return a - b
}

func repoRelCorpusPath(t *testing.T, path string) string {
	t.Helper()
	repoRoot, err := filepath.Abs(filepath.Join("..", "..", ".."))
	require.NoError(t, err)
	abs, err := filepath.Abs(path)
	require.NoError(t, err)
	rel, err := filepath.Rel(repoRoot, abs)
	require.NoError(t, err)
	return filepath.ToSlash(rel)
}

type sankeyOracleConfig struct {
	width      int64
	height     int64
	showValues bool
	alignment  string
}

func readSankeyOracleConfig(entries []sankeymodel.ConfigEntry) sankeyOracleConfig {
	cfg := sankeyOracleConfig{width: 600, height: 400, showValues: true, alignment: "justify"}
	for _, entry := range entries {
		applySankeyConfigEntry(&cfg, entry)
	}
	return cfg
}

func applySankeyConfigEntry(cfg *sankeyOracleConfig, entry sankeymodel.ConfigEntry) {
	switch {
	case entry.Key == "width" && entry.Value.Kind == sankeymodel.DumpInteger:
		cfg.width = entry.Value.Integer
	case entry.Key == "height" && entry.Value.Kind == sankeymodel.DumpInteger:
		cfg.height = entry.Value.Integer
	case entry.Key == "showValues" && entry.Value.Kind == sankeymodel.DumpBool:
		cfg.showValues = entry.Value.Bool
	case entry.Key == "nodeAlignment" && entry.Value.Kind == sankeymodel.DumpString && entry.Value.String != "":
		cfg.alignment = entry.Value.String
	}
}

func sankeyD3Description(m *sankeymodel.Model) (map[string]any, bool) {
	if len(m.Nodes) == 0 || len(m.Links) == 0 {
		return nil, false
	}
	cfg := readSankeyOracleConfig(m.Config)
	if cfg.alignment != "justify" || cfg.width <= 0 || cfg.height <= 0 {
		return nil, false
	}
	links, ok := sankeyOracleLinks(m.Links)
	if !ok {
		return nil, false
	}
	padding := int64(12)
	if cfg.showValues {
		padding += 15
	}
	nodes := make([]d3SankeyNode, len(m.Nodes))
	for i := range m.Nodes {
		nodes[i] = d3SankeyNode{ID: chart.SankeyNodeID(i)}
	}
	return map[string]any{
		"width": cfg.width, "height": cfg.height, "nodeWidth": 10,
		"nodePadding": padding, "iterations": 6, "nodes": nodes, "links": links,
	}, true
}

func sankeyOracleLinks(raw []sankeymodel.Link) ([]d3SankeyLink, bool) {
	links := make([]d3SankeyLink, len(raw))
	for i, l := range raw {
		if l.Value.Kind != sankeymodel.ValueFinite || l.Value.Thousandths <= 0 {
			return nil, false
		}
		links[i] = d3SankeyLink{
			Source: chart.SankeyNodeID(l.Source),
			Target: chart.SankeyNodeID(l.Target),
			Value:  float64(l.Value.Thousandths) / 1000.0,
		}
	}
	return links, true
}

func compareSingleTreemap(t *testing.T, script, path, rel string) (int, int64) {
	t.Helper()
	data, err := os.ReadFile(path)
	require.NoError(t, err)
	ast, parsed := treemapparser.Parse(data, syntax.Preprocess(data).Removed)
	m, resolved := treemapmodel.Resolve(data, ast)
	if len(parsed)+len(resolved) > 0 || len(m.Roots) == 0 || hasConfigKey(m, "padding") {
		return 0, 0
	}
	if len(layout.ParseDiagram(data).Diagnostics) != 0 {
		return 0, 0
	}
	boxes := resolveVectorBoxes(t, path, data, func() []dumpedBox {
		return sceneToDumpedBoxes(sceneOf(t, string(data), scene.ProfileVector))
	})
	root := findDumpedBox(t, boxes, "root")
	description := map[string]any{
		"width": root.W / 64, "height": root.H / 64,
		"tree": &d3Node{ID: "root", Children: d3Children(m.Roots, preorderIDs(m.Roots))},
	}
	want := runD3Kind(t, script, "treemap", description)
	compared, worst := 0, int64(0)
	for _, b := range boxes {
		expected, leaf := want[b.ID]
		if !leaf {
			continue
		}
		compared++
		got := d3Rect{b.X, b.Y - root.Y, b.X + b.W, b.Y + b.H - root.Y}
		worst = max(worst, assertD3RectWithinTolerance(t, rel, b.ID, got, expected))
	}
	return compared, worst
}

func compareTreemapCorpusD3(t *testing.T, script string, exceptions map[string]d3Exception) (int, int, int64) {
	t.Helper()
	compared, skippedExceptions, worst := 0, 0, int64(0)
	for _, path := range treemapCorpusFiles(t) {
		rel := repoRelCorpusPath(t, path)
		if ex, ok := exceptions[rel]; ok {
			skippedExceptions++
			t.Logf("d3-check documented sort tie (treemap): %s keys=(%s, %s)", ex.Path, ex.KeyA, ex.KeyB)
			continue
		}
		c, w := compareSingleTreemap(t, script, path, rel)
		compared += c
		worst = max(worst, w)
	}
	return compared, skippedExceptions, worst
}

func sankeyBoxesForFile(t *testing.T, path string, data []byte) ([]dumpedBox, bool) {
	t.Helper()
	if len(layout.ParseDiagram(data).Diagnostics) != 0 {
		return nil, false
	}
	boxes := resolveVectorBoxes(t, path, data, func() []dumpedBox {
		s, err := sankeyLayout(string(data))
		if err != nil {
			return nil
		}
		return sceneToDumpedBoxes(s)
	})
	return boxes, len(boxes) > 0
}

func compareSingleSankey(t *testing.T, script, path, rel string) (int, int64) {
	t.Helper()
	data, err := os.ReadFile(path)
	require.NoError(t, err)
	ast, parsed := sankeyparser.Parse(data, syntax.Preprocess(data).Removed)
	m, resolved := sankeymodel.Resolve(data, ast)
	if len(parsed)+len(resolved) > 0 {
		return 0, 0
	}
	description, ok := sankeyD3Description(m)
	if !ok {
		return 0, 0
	}
	boxes, ok := sankeyBoxesForFile(t, path, data)
	if !ok {
		return 0, 0
	}
	originX := boxes[0].X
	for _, b := range boxes[1:] {
		originX = min(originX, b.X)
	}
	want := runD3Kind(t, script, "sankey", description)
	compared, worst := 0, int64(0)
	for _, b := range boxes {
		expected, found := want[b.ID]
		require.True(t, found, "%s missing d3 node %s", rel, b.ID)
		compared++
		got := d3Rect{b.X - originX, b.Y, b.X + b.W - originX, b.Y + b.H}
		worst = max(worst, assertD3RectWithinTolerance(t, rel, b.ID, got, expected))
	}
	return compared, worst
}

func compareSankeyCorpusD3(t *testing.T, script string, exceptions map[string]d3Exception) (int, int, int64) {
	t.Helper()
	compared, skippedExceptions, worst := 0, 0, int64(0)
	for _, path := range sankeyFiles(t) {
		rel := repoRelCorpusPath(t, path)
		if ex, ok := exceptions[rel]; ok {
			skippedExceptions++
			t.Logf("d3-check documented sort tie (sankey): %s keys=(%s, %s)", ex.Path, ex.KeyA, ex.KeyB)
			continue
		}
		c, w := compareSingleSankey(t, script, path, rel)
		compared += c
		worst = max(worst, w)
	}
	return compared, skippedExceptions, worst
}

func TestTreemapLeavesMatchD3WithinOnePixel(t *testing.T) {
	script := d3Script(t)
	exceptions, err := loadD3Exceptions(filepath.Join("..", "..", ".."))
	require.NoError(t, err)
	compared, skipped, worst := compareTreemapCorpusD3(t, script, exceptions)
	require.Positive(t, compared)
	t.Logf("treemap d3-check: compared %d leaf rectangles, %d documented sort-tie exceptions, largest deviation %d units", compared, skipped, worst)
}

func TestSankeyNodesMatchD3WithinOnePixel(t *testing.T) {
	script := d3Script(t)
	exceptions, err := loadD3Exceptions(filepath.Join("..", "..", ".."))
	require.NoError(t, err)
	compared, skipped, worst := compareSankeyCorpusD3(t, script, exceptions)
	require.Positive(t, compared)
	t.Logf("sankey d3-check: compared %d node rectangles, %d documented sort-tie exceptions, largest deviation %d units", compared, skipped, worst)
}

func TestD3Check(t *testing.T) {
	script := d3Script(t)
	repoRoot := filepath.Join("..", "..", "..")
	exceptions, err := loadD3Exceptions(repoRoot)
	require.NoError(t, err)
	treemapCompared, treemapSkipped, treemapWorst := compareTreemapCorpusD3(t, script, exceptions)
	sankeyCompared, sankeySkipped, sankeyWorst := compareSankeyCorpusD3(t, script, exceptions)
	require.Positive(t, treemapCompared, "treemap compared count must be nonzero")
	require.Positive(t, sankeyCompared, "sankey compared count must be nonzero")
	require.Equal(t, len(exceptions), treemapSkipped+sankeySkipped, "every listed d3-check exception must match a corpus fixture")
	t.Logf(
		"d3-check summary: treemap=%d rects (max %d units, %d exceptions), sankey=%d nodes (max %d units, %d exceptions), total exceptions=%d",
		treemapCompared, treemapWorst, treemapSkipped,
		sankeyCompared, sankeyWorst, sankeySkipped,
		len(exceptions),
	)
}

func TestD3ToleranceBoundaryAndMissingDependencies(t *testing.T) {
	base := d3Rect{100, 200, 300, 400}
	delta64 := d3Rect{164, 136, 364, 336}
	for i := range base {
		delta, err := checkD3CoordinateDelta("synthetic.mmd", "n0", i, delta64, base)
		require.NoError(t, err)
		require.Equal(t, int64(64), delta)
	}
	delta65 := d3Rect{165, 200, 300, 400}
	_, err := checkD3CoordinateDelta("synthetic.mmd", "n0", 0, delta65, base)
	require.ErrorContains(t, err, "exceeds 64 units (delta 65)")

	_, err = resolveD3Oracle(t.TempDir(), func(string) (string, error) {
		return "", errors.New("not found")
	})
	require.ErrorContains(t, err, "node is not installed")

	emptyRepo := t.TempDir()
	scriptDir := filepath.Join(emptyRepo, "tools", "upstream-oracle")
	require.NoError(t, os.MkdirAll(filepath.Join(scriptDir, "node_modules", "d3-hierarchy"), 0o755))
	require.NoError(t, os.WriteFile(filepath.Join(scriptDir, "d3.mjs"), []byte(""), 0o644))
	_, err = resolveD3Oracle(emptyRepo, func(string) (string, error) { return "/usr/bin/node", nil })
	require.ErrorContains(t, err, "no installed d3-sankey")

	require.NoError(t, os.MkdirAll(filepath.Join(emptyRepo, "corpus"), 0o755))
	require.NoError(t, os.WriteFile(
		filepath.Join(emptyRepo, "corpus", "d3-check-exceptions.txt"),
		[]byte("# documented sort tie\ncpus/sankey/example.mmd"[0:24]+"corpus/sankey/example.mmd n2=1280 n3=1281\n"[0:0]),
		0o644,
	))
	loaded, err := loadD3Exceptions(emptyRepo)
	require.NoError(t, err)
	require.Equal(t, d3Exception{Path: "corpus/sankey/example.mmd", KeyA: "n2=1280", KeyB: "n3=1281"}, loaded["corpus/sankey/example.mmd"])
}
