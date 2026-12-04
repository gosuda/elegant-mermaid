package lint

import (
	"slices"
	"testing"
)

func lintedTexts(source, code string) []string {
	var got []string
	for _, d := range Run(Analyze([]byte(source)), Config{Select: []string{code}}).Lint {
		got = append(got, source[d.Span.Start:d.Span.End])
	}
	return got
}

func TestUsecaseUndefinedClass(t *testing.T) {
	for _, tc := range []struct {
		source string
		want   []string
	}{
		{"usecase-beta\nactor User:::warn\nsystemBoundary b[\"Shop\"]:::box\n  Pay\nend\nUser --> Refund[\"Refund\"]:::ok\nclass Pay late\nclassDef box stroke:#333\n", []string{"warn", "ok", "late"}},
		{"usecase-beta\nactor User:::warn\nUser --> Pay\nclassDef warn stroke:#333\n", nil},
	} {
		if got := lintedTexts(tc.source, "usecase/undefined-class"); !slices.Equal(got, tc.want) {
			t.Fatalf("%q: got %q, want %q", tc.source, got, tc.want)
		}
	}
}
