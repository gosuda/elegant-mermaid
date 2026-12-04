package lint

import (
	"bytes"
	"slices"
	"unicode"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	model "github.com/gosuda/elegant-mermaid/internal/model/requirement"
	"github.com/gosuda/elegant-mermaid/internal/source"
)

func requirementLint(m *model.Model, row Row) []diag.Diagnostic {
	switch row.Code {
	case "requirement/duplicate-name":
		return requirementDuplicateNames(m, row)
	case "requirement/duplicate-id":
		return requirementDuplicateIDs(m, row)
	case "requirement/undefined-reference":
		return requirementUndefinedRefs(m, row)
	}
	return nil
}

func requirementDuplicateNames(m *model.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	seen := map[string]bool{}
	for _, declaration := range m.Declarations {
		name := ""
		if declaration.Node.Element {
			name = m.Elements[declaration.Node.Index].Name
		} else {
			name = m.Requirements[declaration.Node.Index].Name
		}
		if name == "" {
			continue
		}
		if seen[name] {
			out = append(out, diagnostic(row, row.Summary, declaration.Span))
		}
		seen[name] = true
	}
	return out
}

func requirementDuplicateIDs(m *model.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	seen := map[string]bool{}
	for _, declaration := range m.IDDeclarations {
		value := declaration.Discarded
		if declaration.Requirement >= 0 {
			value = m.Requirements[declaration.Requirement].Fields[declaration.Field].Value
		}
		if seen[value.Value] {
			out = append(out, diagnostic(row, row.Summary, value.Span))
		}
		seen[value.Value] = true
	}
	return out
}

func requirementUndefinedRefs(m *model.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, relation := range m.Relationships {
		first, second := relation.From, relation.To
		firstNode, secondNode := relation.FromNode, relation.ToNode
		if first.Span.Start > second.Span.Start {
			first, second = second, first
			firstNode, secondNode = secondNode, firstNode
		}
		if firstNode == nil {
			out = append(out, diagnostic(row, row.Summary, first.Span))
		}
		if secondNode == nil {
			out = append(out, diagnostic(row, row.Summary, second.Span))
		}
	}
	return out
}

func requirementUndefinedClasses(src []byte, m *model.Model, row Row) []diag.Diagnostic {
	defined := map[string]bool{}
	for _, definition := range m.ClassDefinitions {
		defined[definition.Name.Value] = true
	}
	seen := map[source.Span]bool{}
	var out []diag.Diagnostic
	explicitClasses := func(classes []model.Value) {
		for _, class := range classes[1:] {
			if !defined[class.Value] && !seen[class.Span] {
				seen[class.Span] = true
				out = append(out, diagnostic(row, row.Summary, requirementNameSpan(src, class.Span)))
			}
		}
	}
	for i := range m.Requirements {
		explicitClasses(m.Requirements[i].Classes)
	}
	for i := range m.Elements {
		explicitClasses(m.Elements[i].Classes)
	}
	slices.SortStableFunc(out, func(a, b diag.Diagnostic) int { return a.Span.Start - b.Span.Start })
	return out
}

func requirementNameSpan(src []byte, span source.Span) source.Span {
	text := src[span.Start:span.End]
	start := span.Start + len(text) - len(bytes.TrimLeftFunc(text, unicode.IsSpace))
	return source.Span{Start: start, End: start + len(bytes.TrimSpace(text))}
}

var requirementRuleNames = []string{"duplicate-name", "duplicate-id", "undefined-reference", "undefined-class"}

func requirementRuleDiagnostics(a *Analysis, row Row) []diag.Diagnostic {
	a.parseKind()
	if row.Code == "requirement/undefined-class" {
		return requirementUndefinedClasses(a.Source, a.requirementModel, row)
	}
	return requirementLint(a.requirementModel, row)
}
