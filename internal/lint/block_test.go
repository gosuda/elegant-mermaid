package lint

import (
	"slices"
	"testing"

	model "github.com/gosuda/elegant-mermaid/internal/model/block"
	syntax "github.com/gosuda/elegant-mermaid/internal/syntax/block"
)

func TestBlockNoBlocks(t *testing.T) {
	row := Row{Code: "block/no-blocks", Summary: "rule message", Help: "rule help"}
	for _, tc := range []struct {
		source string
		want   int
	}{
		{"block-beta\n", 1},
		{"block-beta\nA[\"alpha\"]\n", 0},
	} {
		parsed, _ := syntax.Parse([]byte(tc.source), nil)
		resolved, _ := model.Resolve([]byte(tc.source), parsed)
		got := blockNoBlocks(resolved, row)
		if len(got) != tc.want {
			t.Fatalf("%q: got %v, want %d diagnostics", tc.source, got, tc.want)
		}
		for _, d := range got {
			if d.Code != row.Code || d.Message != row.Summary || d.Help != row.Help || d.Span.Start < 0 || d.Span.End > len(tc.source) {
				t.Fatalf("unexpected diagnostic: %+v", d)
			}
		}
	}
}

func TestBlockColumnsOverflow(t *testing.T) {
	row := Row{Code: "block/columns-overflow", Summary: "rule message", Help: "rule help"}
	for _, tc := range []struct {
		source string
		want   []string
	}{
		{"block-beta\n  columns 2\n  a b c\n  d e\n", []string{"a b c"}},
		{"block-beta\n  columns 3\n  a:2 b c\n", []string{"a:2 b c"}},
		{"block-beta\n  columns 2\n  a space:2\n", []string{"a space:2"}},
		{"block-beta\n  columns 1\n  a block\n    columns 1\n    b c\n  end\n", []string{"a block", "b c"}},
		{"block-beta\n  columns 2\n  a b\n  c a b\n", nil},
		{"block-beta\n  columns 1\n  a --> b\n", nil},
		{"block-beta\n  a b c d\n", nil},
	} {
		parsed, _ := syntax.Parse([]byte(tc.source), nil)
		resolved, _ := model.Resolve([]byte(tc.source), parsed)
		var got []string
		for _, d := range blockColumnsOverflow([]byte(tc.source), resolved, row) {
			got = append(got, tc.source[d.Span.Start:d.Span.End])
		}
		if !slices.Equal(got, tc.want) {
			t.Fatalf("%q: got %q, want %q", tc.source, got, tc.want)
		}
	}
}

func TestBlockUndefinedClass(t *testing.T) {
	for _, tc := range []struct {
		source string
		want   []string
	}{
		{"block-beta\n  a b\n  class a warn  \n  class b ok\n  classDef ok fill:#fff\n", []string{"warn"}},
		{"block-beta\n  a\n  class a ok\n  classDef ok fill:#fff\n", nil},
	} {
		if got := lintedTexts(tc.source, "block/undefined-class"); !slices.Equal(got, tc.want) {
			t.Fatalf("%q: got %q, want %q", tc.source, got, tc.want)
		}
	}
}
