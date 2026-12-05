package architecture_test

import (
	"testing"

	"github.com/stretchr/testify/require"

	model "github.com/gosuda/elegant-mermaid/internal/model/architecture"
	"github.com/gosuda/elegant-mermaid/internal/syntax"
	parser "github.com/gosuda/elegant-mermaid/internal/syntax/architecture"
)

func resolveEntities(t *testing.T, src string) *model.Model {
	t.Helper()
	text := []byte(src)
	prep := syntax.Preprocess(text)
	ast, parsed := parser.Parse(text, prep.Removed)
	require.Empty(t, parsed)
	m, resolved := model.Resolve(text, ast)
	require.Empty(t, resolved)
	require.NotNil(t, m)
	return m
}

func TestLabelsDecodeEntities(t *testing.T) {
	m := resolveEntities(t, "architecture-beta\ntitle T #quot;itle #35;\naccTitle: A #35;cc\ngroup g(cloud)[G #9829;roup]\nservice a(logos:aws)[S #35;ervice]\nservice b \"I #quot;con #35;\" [B #9829;]\nservice c(svc)[C] in g\njunction j in g\na:R - [E #35;dge] - L:b\n")
	require.Equal(t, "T \"itle #", m.Title)
	require.Equal(t, "A #35;cc", m.AccTitle)
	require.Len(t, m.Groups, 1)
	require.Equal(t, "g", m.Groups[0].ID)
	require.Equal(t, "cloud", m.Groups[0].Icon)
	require.Equal(t, "G \u2665roup", m.Groups[0].Title)
	byID := map[string]model.Node{}
	for _, n := range m.Nodes {
		byID[n.ID] = n
	}
	require.Equal(t, "S #ervice", byID["a"].Title)
	require.Equal(t, "logos:aws", byID["a"].Icon)
	require.Equal(t, "I \"con #", byID["b"].IconText)
	require.Equal(t, "B \u2665", byID["b"].Title)
	require.True(t, byID["j"].Junction)
	require.Equal(t, "g", byID["c"].Parent)
	require.Len(t, m.Edges, 1)
	require.Equal(t, "a", m.Edges[0].From)
	require.Equal(t, "b", m.Edges[0].To)
	require.Equal(t, "E #dge", m.Edges[0].Title)
}
