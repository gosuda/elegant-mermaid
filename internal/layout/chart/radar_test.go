package chart_test

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/gosuda/elegant-mermaid/internal/cells"
	"github.com/gosuda/elegant-mermaid/internal/layout"
	model "github.com/gosuda/elegant-mermaid/internal/model/radar"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/gosuda/elegant-mermaid/internal/syntax"
	parser "github.com/gosuda/elegant-mermaid/internal/syntax/radar"
)

func radarCorpusFiles(t *testing.T) []string {
	t.Helper()
	paths, err := filepath.Glob(filepath.Join("..", "..", "..", "corpus", "radar", "*", "*.mmd"))
	require.NoError(t, err)
	require.NotEmpty(t, paths)
	slices.Sort(paths)
	return paths
}

func radarModel(t *testing.T, source []byte) *model.Model {
	t.Helper()
	start, ds := parser.Parse(source, syntax.Preprocess(source).Removed)
	require.Empty(t, ds)
	m, _ := model.Resolve(source, start)
	return m
}

func TestRadarSeriesLabels(t *testing.T) {
	for _, path := range radarCorpusFiles(t) {
		data, err := os.ReadFile(path)
		require.NoError(t, err)
		if len(layout.ParseDiagram(data).Diagnostics) != 0 {
			continue
		}
		m := radarModel(t, data)
		s := sceneOf(t, string(data), scene.ProfileVector)
		texts := textContents(s)
		for series := range usedSeries(s) {
			label := m.Curves[series].Label
			if label == "" || !m.Options.ShowLegend {
				continue
			}
			require.True(t, texts[label], "%s: series %d has no label", path, series)
		}
	}
}

func TestRadarCellProfileEqualsVector(t *testing.T) {
	for _, path := range radarCorpusFiles(t) {
		data, err := os.ReadFile(path)
		require.NoError(t, err)
		if len(layout.ParseDiagram(data).Diagnostics) != 0 {
			continue
		}
		vector := sceneOf(t, string(data), scene.ProfileVector)
		cell := sceneOf(t, string(data), scene.ProfileCell)
		require.Equal(t, vector.Canvas, cell.Canvas, path)
		require.Equal(t, vector.Boxes, cell.Boxes, path)
		require.Equal(t, vector.Labels, cell.Labels, path)
	}
}

func radarCellText(t *testing.T, source string) string {
	t.Helper()
	s := sceneOf(t, source, scene.ProfileCell)
	result, err := cells.Render(s, cells.Options{})
	require.NoError(t, err)
	require.Zero(t, result.RefusedClusters)
	return string(result.Text)
}

func TestRadarCellTextKeepsWholeLabels(t *testing.T) {
	narrowTitle := strings.TrimSpace(strings.Repeat("Quarterly planning for operational efficiency and international distribution ", 2))
	hiddenLegend := strings.Repeat("i", 48)
	controls := strings.Repeat("i", 20)
	for _, tc := range []struct {
		name, source  string
		want, notWant []string
	}{
		{"four axes", "radar-beta\n  axis Security, Reliability, Cost, Velocity\n  curve Platform {4,5,3,4}\n  curve Legacy {2,3,4,2}\n", []string{"Security", "Reliability", "Cost", "Velocity", "Platform", "Legacy"}, nil},
		{"escaped line ends", "radar-beta\n  axis a, b[\"" + controls + "\\r\\nZ\"], c, d\n  curve x{1,2,3,4}\n  showLegend false\n", []string{controls + "\uFFFD\uFFFDZ"}, nil},
		{"narrow title", "radar-beta\n  title " + narrowTitle + "\n  axis Speed, Quality, Cost\n  curve Alpha {3,4,2}\n", []string{narrowTitle, "Speed", "Quality", "Cost", "Alpha"}, nil},
		{"hidden legend", "radar-beta\n  axis Alpha, Beta, Gamma\n  curve " + hiddenLegend + " {1,2,3}\n  showLegend false\n", []string{"Alpha", "Beta", "Gamma"}, []string{hiddenLegend}},
		{"ordinary axes", "radar-beta\n  axis Speed, Quality, Cost\n  curve Alpha {3,4,2}\n  curve Beta {2,3,5}\n", []string{"Speed", "Quality", "Cost", "Alpha", "Beta"}, nil},
	} {
		t.Run(tc.name, func(t *testing.T) {
			text := radarCellText(t, tc.source)
			for _, want := range tc.want {
				require.Contains(t, text, want)
			}
			for _, unwanted := range tc.notWant {
				require.NotContains(t, text, unwanted)
			}
		})
	}
}
