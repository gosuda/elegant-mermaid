package lint

import (
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	model "github.com/gosuda/elegant-mermaid/internal/model/sequence"
	syntax "github.com/gosuda/elegant-mermaid/internal/syntax/sequence"
)

func TestSequenceNoActivateWithoutDeactivate(t *testing.T) {
	row := Row{Code: "sequence/no-activate-without-deactivate", Summary: "rule message", Help: "rule help"}
	for _, tc := range []struct {
		source string
		want   int
	}{
		{"sequenceDiagram\nparticipant A\nactivate A\n", 1},
		{"sequenceDiagram\nparticipant A\nactivate A\ndeactivate A\n", 0},
	} {
		parsed, _ := syntax.Parse([]byte(tc.source), nil)
		resolved, _ := model.Resolve([]byte(tc.source), parsed)
		got := sequenceNoActivateWithoutDeactivate(resolved, row)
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

func TestSequencePreferExplicitParticipants(t *testing.T) {
	row := Row{Code: "sequence/prefer-explicit-participants", Summary: "rule message", Help: "rule help"}
	for _, tc := range []struct {
		source string
		want   int
	}{
		{"sequenceDiagram\nA->>B: hi\n", 2},
		{"sequenceDiagram\nparticipant A\nparticipant B\nA->>B: hi\n", 0},
	} {
		parsed, _ := syntax.Parse([]byte(tc.source), nil)
		resolved, _ := model.Resolve([]byte(tc.source), parsed)
		got := sequencePreferExplicitParticipants(resolved, row)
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

func TestSequenceDuplicateParticipant(t *testing.T) {
	row := Row{Code: "sequence/duplicate-participant", Summary: "rule message", Help: "rule help"}
	for _, tc := range []struct {
		source string
		want   int
	}{
		{"sequenceDiagram\nparticipant A\nparticipant A\n", 1},
		{"sequenceDiagram\nparticipant A\n", 0},
	} {
		parsed, _ := syntax.Parse([]byte(tc.source), nil)
		resolved, _ := model.Resolve([]byte(tc.source), parsed)
		got := sequenceDuplicateParticipant(resolved, row)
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

type umlTextCase struct {
	code, source string
	want         int
	fixed        string
}

func checkUMLTextCases(t *testing.T, cases []umlTextCase) {
	t.Helper()
	for _, tc := range cases {
		got := withCode(LintSource([]byte(tc.source), Config{}).Diagnostics, tc.code)
		require.Len(t, got, tc.want, "%s: %q", tc.code, tc.source)
		want := tc.fixed
		if want == "" {
			want = tc.source
		}
		after, _ := ApplyFixes([]byte(tc.source), Config{}, diag.FixSafe)
		require.Equal(t, want, string(after), "%s: %q", tc.code, tc.source)
	}
}

func TestSequenceTextRules(t *testing.T) {
	const colon, unclosed, noteOf = "sequence/message-colon-missing", "sequence/block-unclosed", "sequence/note-position-of"
	checkUMLTextCases(t, []umlTextCase{
		{colon, "sequenceDiagram\nA->>B: hi\n", 0, ""},
		{colon, "sequenceDiagram\nloop A->>B\nA->>B: x\nend\n", 0, ""},
		{colon, "sequenceDiagram\nNote over A: x->>y\n", 0, ""},
		{colon, "sequenceDiagram\nA->>B hi\n", 1, ""},
		{colon, "sequenceDiagram\nparticipant Bob Smith\nA->>Bob Smith\n", 1, ""},
		{colon, "sequenceDiagram\nA->>B: x\nA-)+B ping\n", 1, "sequenceDiagram\nA->>B: x\nA-)+B: ping\n"},
		{colon, "sequenceDiagram\nmy-service->>B", 1, "sequenceDiagram\nmy-service->>B:"},
		{unclosed, "sequenceDiagram\nloop a\nA->>B: x\nend\n", 0, ""},
		{unclosed, "sequenceDiagram\nloop a\nA->>B: x", 1, ""},
		{unclosed, "sequenceDiagram\r\n\tpar_over a\r\n\tA->>B: x\r\n", 1, ""},
		{unclosed, "sequenceDiagram\nloop a\nA->>B: x; end\nloop b\nA->>B: y\n", 1, ""},
		{noteOf, "sequenceDiagram\nnote right of A: x\nnote over A: y\n", 0, ""},
		{noteOf, "sequenceDiagram\nNOTE Left A: x\n", 1, "sequenceDiagram\nNOTE Left of A: x\n"},
	})
}

func TestSequenceBlockUnclosedHasNoFix(t *testing.T) {
	row := Row{Code: "sequence/block-unclosed", Summary: "rule message", Help: "rule help"}
	for _, src := range []string{
		"sequenceDiagram\nloop a\nA->>B: x",
		"sequenceDiagram\r\n\tpar_over a\r\n\tA->>B: x\r\n",
		"sequenceDiagram\nloop a\nA->>B: x; end\nloop b\nA->>B: y\n",
	} {
		got := withCode(LintSource([]byte(src), Config{}).Diagnostics, row.Code)
		require.Len(t, got, 1, "%q", src)
		require.Empty(t, got[0].Fixes, "%q", src)
	}
}
