package lint

import (
	"bytes"
	"slices"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	model "github.com/gosuda/elegant-mermaid/internal/model/state"
	"github.com/gosuda/elegant-mermaid/internal/source"
)

func stateLint(m *model.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	var walk func([]model.StatementOccurrence)
	walk = func(statements []model.StatementOccurrence) {
		ids := map[string]bool{}
		transitions := map[[3]string]bool{}
		for _, s := range statements {
			if s.HasBody && s.StatementCount == 0 && row.Code == "state/empty-composite" {
				out = append(out, diagnostic(row, row.Summary, s.Span))
			}
			walk(s.Body)
			if stateOccurrenceMatches(s, row.Code, ids, transitions) {
				out = append(out, diagnostic(row, row.Summary, s.Span))
			}
		}
	}
	walk(m.Occurrences)
	return out
}

func stateOccurrenceMatches(s model.StatementOccurrence, code string, ids map[string]bool, transitions map[[3]string]bool) bool {
	if s.ID != "" {
		duplicate := ids[s.ID]
		ids[s.ID] = true
		return code == "state/duplicate-state" && duplicate
	}
	if s.From == "" {
		return false
	}
	key := [3]string{s.From, s.To, s.Label}
	duplicate := transitions[key]
	transitions[key] = true
	return code == "state/duplicate-transition" && duplicate ||
		code == "state/self-transition" && s.From == s.To && s.From != "[*]"
}

var stateRuleNames = []string{
	"duplicate-state", "duplicate-transition", "self-transition", "empty-composite",
	"transition-arrow-typo", "label-double-in-double", "undefined-class",
}

func stateRuleDiagnostics(a *Analysis, row Row) []diag.Diagnostic {
	switch row.Code {
	case "state/transition-arrow-typo":
		return stateTransitionArrowTypo(&a.Block, row)
	case "state/label-double-in-double":
		return umlLabelDoubleInDouble(&a.Block, row)
	}
	a.parseKind()
	if row.Code == "state/undefined-class" {
		return stateUndefinedClass(a.stateModel, row)
	}
	return stateLint(a.stateModel, row)
}

func stateUndefinedClass(m *model.Model, row Row) []diag.Diagnostic {
	defined := map[string]bool{}
	for _, definition := range m.ClassDefinitions {
		defined[definition.ID] = true
	}
	seen := map[source.Span]bool{}
	var out []diag.Diagnostic
	for _, state := range m.States {
		for _, class := range state.Classes {
			if defined[class.Value] || seen[class.Span] || class.Span.End <= class.Span.Start {
				continue
			}
			seen[class.Span] = true
			out = append(out, diagnostic(row, row.Summary, class.Span))
		}
	}
	slices.SortFunc(out, func(a, b diag.Diagnostic) int { return a.Span.Start - b.Span.Start })
	return out
}

func stateArrowAt(src []byte, ln sourceLine, from, limit int) (int, bool) {
	for i := from + 1; i+1 < limit; i++ {
		if src[i] == '-' && src[i+1] == '>' && src[i-1] != '-' && (i+2 == ln.end || src[i+2] != '>') && !umlQuoted(src, ln.start, i) {
			return i, true
		}
	}
	return 0, false
}

func stateTransitionArrowTypo(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, ln := range codeLines(b) {
		first := skipBlanks(b.Source, ln.start, ln.end)
		if umlKeywordAt(b.Source, first, ln.end, "note") {
			continue
		}
		limit := ln.end
		if colon := bytes.IndexByte(b.Source[ln.start:ln.end], ':'); colon >= 0 {
			limit = ln.start + colon
		}
		at, ok := stateArrowAt(b.Source, ln, first, limit)
		if !ok {
			continue
		}
		if _, anchored := errorStartIn(b, at, ln.end+1); !anchored {
			continue
		}
		found := diagnostic(row, row.Summary, source.Span{Start: at, End: at + 2})
		found.Fixes = []diag.Fix{safeFix("Replace -> with -->", replaceEdit(at, at+2, "-->"))}
		out = append(out, found)
	}
	return out
}
