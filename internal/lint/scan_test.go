package lint

import (
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	"github.com/gosuda/elegant-mermaid/internal/source"
)

func spanOf(start, end int) source.Span {
	return source.Span{Start: start, End: end}
}

func lineTexts(b *Block) []string {
	var out []string
	for _, ln := range codeLines(b) {
		out = append(out, string(b.Source[ln.start:ln.end]))
	}
	return out
}

func TestCodeLinesSkipWhatThePreprocessorRemoves(t *testing.T) {
	src := "---\ntitle: a #x; b\n---\nflowchart LR\n  %% A #foo; comment\n\n  A --> B\r\n  %%{init: {\"theme\": \"dark\"}}%%\n  B --> C"
	a := Analyze([]byte(src))
	require.Equal(t, []string{"flowchart LR", "  A --> B", "  B --> C"}, lineTexts(&a.Block))
}

func TestErrorStartInAnchorsOnlyErrors(t *testing.T) {
	b := &Block{Syntax: []diag.Diagnostic{
		{Severity: diag.SeverityWarning, Span: spanOf(3, 4)},
		{Severity: diag.SeverityError, Span: spanOf(7, 9)},
	}}
	_, found := errorStartIn(b, 0, 7)
	require.False(t, found, "a warning or an error outside the range is no anchor")
	at, found := errorStartIn(b, 5, 8)
	require.True(t, found)
	require.Equal(t, 7, at)
}

func TestMermaidEntityFollowsTheUpstreamToken(t *testing.T) {
	for _, c := range []struct {
		src  string
		name string
		end  int
		ok   bool
	}{
		{"#quot; x", "quot", 6, true},
		{"#9829;", "9829", 6, true},
		{"#x41;", "x41", 5, true},
		{"#a_b;", "a_b", 5, true},
		{"#quot x", "", 0, false},
		{"#;", "", 0, false},
		{"#a-b;", "", 0, false},
		{"#quot", "", 0, false},
	} {
		name, end, ok := mermaidEntity([]byte(c.src), 0)
		require.Equal(t, c.ok, ok, c.src)
		require.Equal(t, c.name, name, c.src)
		require.Equal(t, c.end, end, c.src)
	}
}

func TestEntityDecodesMatchesTheRenderer(t *testing.T) {
	for code, want := range map[string]bool{
		"#quot;": true, "#9829;": true, "#35;": true, "#infin;": true,
		"&quot;": true, "&#35;": true, "&#x23;": true,
		"#foo;": false, "#x41;": false, "#0;": false, "#99999999;": false, "#55296;": false,
		"&foo;": false, "&#0;": false, "&#xD800;": false,
	} {
		require.Equal(t, want, entityDecodes(code), code)
	}
}

func TestHTMLEntityForms(t *testing.T) {
	for _, c := range []struct {
		src  string
		name string
		ok   bool
	}{
		{"&quot;", "quot", true},
		{"&#35;", "#35", true},
		{"&#x1F600;", "#x1F600", true},
		{"&amp b", "", false},
		{"&#xZZ;", "", false},
		{"& b;", "", false},
	} {
		name, end, ok := htmlEntity([]byte(c.src), 0)
		require.Equal(t, c.ok, ok, c.src)
		require.Equal(t, c.name, name, c.src)
		if ok {
			require.Equal(t, len(c.src), end, c.src)
		}
	}
}

func TestCharacterTables(t *testing.T) {
	require.Equal(t, "--", lookalikes['\u2014'].ascii)
	require.Equal(t, "-->", lookalikes['\u2192'].ascii)
	require.Empty(t, lookalikes['\u2190'].ascii, "a left arrow has no single reading")
	require.Equal(t, "\"", lookalikes['\u201C'].ascii)
	require.NotContains(t, lookalikes, ' ')
	require.Equal(t, "zero width space", invisibles['\u200B'])
	require.NotContains(t, invisibles, '\u200D', "a zero width joiner builds emoji sequences")
	require.Equal(t, "no-break space", nonstandardSpaces['\u00A0'])
	require.Equal(t, "em dash", lookalikes['\u2014'].name)
	require.NotContains(t, nonstandardSpaces, '\t')
}

func TestSafeFixBuilder(t *testing.T) {
	fix := safeFix("Replace", replaceEdit(2, 5, "x"))
	require.Equal(t, diag.FixSafe, fix.Safety)
	require.Equal(t, []diag.Edit{{Span: spanOf(2, 5), NewText: "x"}}, fix.Edits)
}
