package lint

import (
	"slices"
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	model "github.com/gosuda/elegant-mermaid/internal/model/sankey"
	syn "github.com/gosuda/elegant-mermaid/internal/syntax/sankey"
)

func TestSankeyLintPredicates(t *testing.T) {
	cases := []struct{ code, trigger, clean string }{
		{"sankey/non-positive-value", "A,B,0\n", "A,B,1\n"},
		{"sankey/duplicate-link", "A,B,1\nA,B,2\n", "A,B,1\nB,A,2\n"},
		{"sankey/self-loop", "A,A,1\n", "A,B,1\n"},
	}
	for _, tc := range cases {
		t.Run(tc.code, func(t *testing.T) {
			for _, input := range []struct {
				body string
				want int
			}{{tc.trigger, 1}, {tc.clean, 0}} {
				checkSankeyRuleCase(t, tc.code, input.body, input.want)
			}
		})
	}
}

func checkSankeyRuleCase(t *testing.T, code, text string, want int) {
	t.Helper()
	source := []byte("sankey-beta\n" + text)
	file, errors := syn.Parse(source, nil)
	if len(errors) != 0 {
		t.Fatalf("parse: %+v", errors)
	}
	m, _ := model.Resolve(source, file)
	got := sankeyLint(m, Row{Code: code, Summary: "finding", Help: "help"})
	if len(got) != want {
		t.Fatalf("%s: %+v", source, got)
	}
	for _, d := range got {
		checkSankeyFinding1(t, d, code, text)
	}
}

func checkSankeyFinding1(t *testing.T, d diag.Diagnostic, code string, text string) {
	t.Helper()
	if d.Code != code || d.Message != "finding" || d.Help != "help" || d.Span.End > len("sankey-beta\n")+len(text) || d.Span.End <= d.Span.Start {
		t.Fatalf("bad finding: %+v", d)
	}
}

func TestSankeyCSVQuote(t *testing.T) {
	fields := "the line has 4 fields, but a sankey link has 3"
	blanks := "blanks outside the quotes of a field"
	for _, tc := range []struct {
		source string
		want   []string
	}{
		{"sankey-beta\nCoal,Grid,1,500\n", []string{fields}},
		{"sankey-beta\n\"Solar\" ,Grid,4\nC,D,1\n", []string{blanks}},
		{"sankey-beta\nGrid, \"Homes\",12\n", []string{blanks}},
		{"sankey-beta\nBio\"mass,Grid,5\n", []string{"the unquoted field Bio\"mass contains a quote"}},
		{"sankey-beta\n\"Two\nlines, more\",B,1,9\n", []string{fields}},
		{"sankey-beta\n\"Wind, offshore\",Grid,10\n\"A \"\"x\"\"\",B,2\nA ,B ,10\nC,D,\"1\"  ", nil},
	} {
		var got []string
		for _, d := range Run(Analyze([]byte(tc.source)), Config{Select: []string{"sankey/csv-quote"}}).Lint {
			got = append(got, d.Message)
		}
		if !slices.Equal(got, tc.want) {
			t.Fatalf("%q: got %q, want %q", tc.source, got, tc.want)
		}
	}
}
