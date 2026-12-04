package lint

import (
	"slices"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	model "github.com/gosuda/elegant-mermaid/internal/model/usecase"
)

func usecaseUndefinedClasses(m *model.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, ref := range m.ClassRefs {
		if !slices.ContainsFunc(m.Definitions, func(d model.Definition) bool { return d.Name == ref.Name }) {
			out = append(out, diagnostic(row, row.Summary, ref.Span))
		}
	}
	return out
}

var usecaseRuleNames = []string{"undefined-class"}

func usecaseRuleDiagnostics(a *Analysis, row Row) []diag.Diagnostic {
	a.parseKind()
	return usecaseUndefinedClasses(a.usecaseModel, row)
}
