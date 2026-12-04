package lint

import (
	"slices"
	"strings"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	flowmodel "github.com/gosuda/elegant-mermaid/internal/model/flowchart"
	"github.com/gosuda/elegant-mermaid/internal/source"
)

const (
	kindFlowchart = "flowchart"
	firstDeclared = "first declared here"
)

var styleProperties = []string{
	"animation", "background", "background-color", "border", "border-color", "border-radius", "border-width",
	"color", "display", "fill", "fill-opacity", "font-family", "font-size", "font-style", "font-weight",
	"height", "line-height", "margin", "opacity", "padding", "rx", "ry", "stroke", "stroke-dasharray",
	"stroke-dashoffset", "stroke-linecap", "stroke-linejoin", "stroke-opacity", "stroke-width",
	"text-align", "text-decoration", "visibility", "width",
}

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
		"flowchart/edge-marker-ambiguity":          flowchart(gluedMarkers),
		"flowchart/arrow-spaced":                   flowchartText(spacedArrows),
		"flowchart/arrow-reversed":                 flowchartText(reversedArrows),
		"flowchart/edge-label-pipe":                flowchartText(pipedEdgeLabels),
		"flowchart/edge-label-dashes":              flowchartText(dashedEdgeLabels),
		"flowchart/text-after-quoted-label":        flowchartOnly(trailingTexts),
		"flowchart/label-needs-quotes":             flowchartText(bracketedLabels),
		"flowchart/direction-case":                 flowchartText(directionCase),
		"flowchart/undefined-class":                flowchart(undefinedClasses),
		"flowchart/style-missing-colon":            flowchartOnly(styleMissingColon),
		"flowchart/style-target-unused":            flowchart(unusedStyleTargets),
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

func trailingTexts(a *Analysis, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, span := range a.Flowchart().TrailingTexts {
		start, end := lineAround(a.Source, span.Start)
		if _, broken := errorStartIn(&a.Block, start, end+1); !broken {
			out = append(out, diagnostic(row, row.Summary, span))
		}
	}
	return out
}

func gluedMarkers(m *flowmodel.Model, row Row) []diag.Diagnostic {
	out := spansDiagnostics(m.GluedMarkers, row)
	for i := range out {
		at := out[i].Span.End
		out[i].Fixes = []diag.Fix{safeFix("Insert a space after the edge marker", replaceEdit(at, at, " "))}
	}
	return out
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

func undefinedClasses(m *flowmodel.Model, row Row) []diag.Diagnostic {
	defined := map[string]bool{}
	for _, def := range m.ClassDefs {
		for _, name := range def.Names {
			defined[name] = true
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

func unusedStyleTargets(m *flowmodel.Model, row Row) []diag.Diagnostic {
	used := groupIDs(m)
	for _, n := range m.Nodes {
		if len(n.Decls) > 0 {
			used[n.ID] = true
		}
	}
	var out []diag.Diagnostic
	for _, ref := range m.StyleRefs {
		if !used[ref.Name] {
			out = append(out, diagnostic(row, row.Summary, ref.Span))
		}
	}
	return out
}

func styleMissingColon(a *Analysis, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, list := range a.Flowchart().StyleLists {
		start := list.Start
		for at := list.Start; at <= list.End; at++ {
			if at < list.End && a.Source[at] != ',' {
				continue
			}
			from := skipBlanks(a.Source, start, at)
			if entry := (source.Span{Start: from, End: trimEnd(a.Source, from, at)}); colonless(a.Source[entry.Start:entry.End]) {
				out = append(out, diagnostic(row, row.Summary, entry))
			}
			start = at + 1
		}
	}
	return out
}

func colonless(entry []byte) bool {
	text := string(entry)
	cut := strings.IndexAny(text, " \t=")
	if cut <= 0 || strings.Contains(text, ":") {
		return false
	}
	return strings.TrimLeft(text[cut:], " \t=") != "" && slices.Contains(styleProperties, text[:cut])
}
