package lint

import (
	"strings"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	model "github.com/gosuda/elegant-mermaid/internal/model/agentflow"
)

func agentflowUndefinedClasses(m *model.Model, row Row) []diag.Diagnostic {
	defined := map[string]bool{}
	for _, definition := range m.ClassDefs {
		for id := range strings.SplitSeq(definition.ID, ",") {
			defined[id] = true
		}
	}
	var out []diag.Diagnostic
	for _, ref := range m.ClassRefs {
		if !defined[ref.Name] {
			out = append(out, diagnostic(row, row.Summary, ref.Span))
		}
	}
	return out
}

var agentflowRuleNames = []string{"undefined-class"}

func agentflowRuleDiagnostics(a *Analysis, row Row) []diag.Diagnostic {
	a.parseKind()
	return agentflowUndefinedClasses(a.agentflowModel, row)
}
