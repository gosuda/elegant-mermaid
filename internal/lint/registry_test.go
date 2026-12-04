package lint

import (
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/gosuda/elegant-mermaid/internal/gen"
)

var pendingRules = map[string]string{
	"common/frontmatter-must-be-first": "P1",
}

func executableRow(row Row) bool {
	return row.Source == "own" ||
		strings.HasPrefix(row.Source, "mermaid-lint:") && !strings.HasPrefix(row.Source, "mermaid-lint:suppression-")
}

func TestEveryAdoptedRuleRuns(t *testing.T) {
	for _, row := range gen.LintRules {
		if !executableRow(row) {
			continue
		}
		_, runs := ruleTable[row.Code]
		_, pending := pendingRules[row.Code]
		require.NotEqual(t, runs, pending, "%s: an adopted rule needs a function; remove it from pendingRules once it has one", row.Code)
	}
	for code := range ruleTable {
		_, known := Describe(code)
		require.True(t, known, "%s has a function but no registry row", code)
	}
}
