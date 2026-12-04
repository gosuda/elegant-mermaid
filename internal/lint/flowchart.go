package lint

import (
	"github.com/gosuda/elegant-mermaid/internal/diag"
	flowmodel "github.com/gosuda/elegant-mermaid/internal/model/flowchart"
	"github.com/gosuda/elegant-mermaid/internal/source"
)

const (
	kindFlowchart = "flowchart"
	firstDeclared = "first declared here"
)

func flowchartRules() map[string]ruleFunc {
	return map[string]ruleFunc{
		"flowchart/duplicate-ids":                  flowchart(duplicateIDs),
		"flowchart/label-at-in-unquoted":           flowchart(labelAtInUnquoted),
		"flowchart/subgraph-id-collision":          flowchart(subgraphIDCollision),
		"flowchart/prefer-flowchart":               flowchartText(preferFlowchart),
		"flowchart/require-direction":              flowchartText(requireDirection),
		"flowchart/no-duplicate-edges":             flowchartOnly(duplicateEdges),
		"flowchart/no-self-loop":                   flowchartOnly(selfLoops),
		"flowchart/no-empty-labels":                flowchart(emptyLabels),
		"flowchart/no-orphan-nodes":                flowchart(orphanNodes),
		"flowchart/no-duplicate-node-declarations": flowchart(repeatedDecls),
	}
}

func flowchartOnly(rule ruleFunc) ruleFunc {
	return func(a *Analysis, row Row) []diag.Diagnostic {
		if a.Block.Kind != kindFlowchart {
			return nil
		}
		return rule(a, row)
	}
}

func flowchart(rule func(m *flowmodel.Model, row Row) []diag.Diagnostic) ruleFunc {
	return flowchartOnly(func(a *Analysis, row Row) []diag.Diagnostic {
		return rule(a.Flowchart(), row)
	})
}

func flowchartText(rule func(b *Block, row Row) []diag.Diagnostic) ruleFunc {
	return flowchartOnly(func(a *Analysis, row Row) []diag.Diagnostic {
		return rule(&a.Block, row)
	})
}

func spansDiagnostics(spans []source.Span, row Row) []diag.Diagnostic {
	out := make([]diag.Diagnostic, 0, len(spans))
	for _, span := range spans {
		out = append(out, diagnostic(row, row.Summary, span))
	}
	return out
}

func duplicateIDs(m *flowmodel.Model, row Row) []diag.Diagnostic {
	return declsAgainstFirst(m, row, func(first, later string) bool { return first != later })
}

func repeatedDecls(m *flowmodel.Model, row Row) []diag.Diagnostic {
	return declsAgainstFirst(m, row, func(first, later string) bool { return first == later })
}

func declsAgainstFirst(m *flowmodel.Model, row Row, clash func(first, later string) bool) []diag.Diagnostic {
	var out []diag.Diagnostic
	for i := range m.Nodes {
		var first *flowmodel.Decl
		for j := range m.Nodes[i].Decls {
			d := &m.Nodes[i].Decls[j]
			switch {
			case !d.HasLabel:
			case first == nil:
				first = d
			case clash(first.Label, d.Label):
				out = append(out, relatedDiagnostic(row, d.ID, first.ID))
			}
		}
	}
	return out
}

func relatedDiagnostic(row Row, span, first source.Span) diag.Diagnostic {
	found := diagnostic(row, row.Summary, span)
	found.Related = []diag.Related{{Span: first, Message: firstDeclared}}
	return found
}

func subgraphIDCollision(m *flowmodel.Model, row Row) []diag.Diagnostic {
	return spansDiagnostics(m.SubgraphCollisions, row)
}

func labelAtInUnquoted(m *flowmodel.Model, row Row) []diag.Diagnostic {
	return spansDiagnostics(m.UnquotedAtSpans, row)
}

func emptyLabels(m *flowmodel.Model, row Row) []diag.Diagnostic {
	return spansDiagnostics(m.EmptyLabels, row)
}

func linkSpan(src []byte, span source.Span) source.Span {
	start := skipBlanks(src, span.Start, span.End)
	return source.Span{Start: start, End: trimEnd(src, start, span.End)}
}

type edgeKey struct {
	from, to, label string
}

func duplicateEdges(a *Analysis, row Row) []diag.Diagnostic {
	first := map[edgeKey]source.Span{}
	var out []diag.Diagnostic
	for _, e := range a.Flowchart().Edges {
		key, span := edgeKey{from: e.From, to: e.To, label: e.Label}, linkSpan(a.Source, e.Span)
		if prior, seen := first[key]; seen {
			out = append(out, relatedDiagnostic(row, span, prior))
			continue
		}
		first[key] = span
	}
	return out
}

func selfLoops(a *Analysis, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, e := range a.Flowchart().Edges {
		if e.From == e.To {
			out = append(out, diagnostic(row, row.Summary, linkSpan(a.Source, e.Span)))
		}
	}
	return out
}

func groupIDs(m *flowmodel.Model) map[string]bool {
	ids := make(map[string]bool, len(m.Groups))
	for _, g := range m.Groups {
		ids[g.ID] = true
	}
	return ids
}

func orphanNodes(m *flowmodel.Model, row Row) []diag.Diagnostic {
	linked, groups := map[string]bool{}, groupIDs(m)
	for _, e := range m.Edges {
		linked[e.From], linked[e.To] = true, true
	}
	var out []diag.Diagnostic
	for _, n := range m.Nodes {
		if len(n.Decls) > 0 && !linked[n.ID] && !groups[n.ID] {
			out = append(out, diagnostic(row, row.Summary, n.Decls[0].ID))
		}
	}
	return out
}
