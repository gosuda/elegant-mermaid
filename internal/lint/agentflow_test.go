package lint

import (
	"slices"
	"testing"
)

func TestAgentflowUndefinedClass(t *testing.T) {
	for _, tc := range []struct {
		source string
		want   []string
	}{
		{"agentflow-beta TB\n  a[\"Plan\"]:::warn --> b[\"Act\"]\n  class b late\n  classDef calm,cool fill:#eef\n", []string{"warn", "late"}},
		{"agentflow-beta TB\n  a[\"Plan\"]:::cool --> b[\"Act\"]\n  class b default\n  classDef calm,cool fill:#eef\n  classDef default fill:#fff\n", nil},
	} {
		if got := lintedTexts(tc.source, "agentflow/undefined-class"); !slices.Equal(got, tc.want) {
			t.Fatalf("%q: got %q, want %q", tc.source, got, tc.want)
		}
	}
}
