package lint

import (
	"bytes"
	"strings"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	model "github.com/gosuda/elegant-mermaid/internal/model/class"
	"github.com/gosuda/elegant-mermaid/internal/source"
)

var (
	classLeftHeads   = []string{"<|", "()", "<", "*", "o"}
	classRightHeads  = []string{"|>", "()", ">", "*", "o"}
	classSpacedLeft  = []string{"<|", "()", "<", "*"}
	classSpacedRight = []string{"|>", "()", ">", "*"}
)

func classLint(m *model.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	switch row.Code {
	case "class/duplicate-class":
		seen := make([]bool, len(m.Classes))
		for _, declaration := range m.Declarations {
			if seen[declaration.Class] {
				out = append(out, diagnostic(row, row.Summary, declaration.Span))
			}
			seen[declaration.Class] = true
		}
	case "class/no-duplicate-methods":
		seen := make([]map[string]bool, len(m.Classes))
		for _, member := range m.MethodCandidates {
			if seen[member.Class] == nil {
				seen[member.Class] = make(map[string]bool)
			}
			if seen[member.Class][member.Key] {
				out = append(out, diagnostic(row, row.Summary, member.Span))
			}
			seen[member.Class][member.Key] = true
		}
	case "class/undefined-class":
		out = classUndefinedClass(m, row)
	}
	return out
}

func classUndefinedClass(m *model.Model, row Row) []diag.Diagnostic {
	defined := map[string]bool{"default": true}
	for _, definition := range m.Definitions {
		defined[definition.Name] = true
	}
	var out []diag.Diagnostic
	for _, reference := range m.CSSReferences {
		if !defined[reference.Name] && reference.Span.End > reference.Span.Start {
			out = append(out, diagnostic(row, row.Summary, reference.Span))
		}
	}
	return out
}

var classRuleNames = []string{"duplicate-class", "no-duplicate-methods", "relation-arrow-typo", "angle-generics", "undefined-class"}

func classRuleDiagnostics(a *Analysis, row Row) []diag.Diagnostic {
	switch row.Code {
	case "class/relation-arrow-typo":
		return classRelationArrowTypo(&a.Block, row)
	case "class/angle-generics":
		return classAngleGenerics(&a.Block, row)
	}
	a.parseKind()
	return classLint(a.classModel, row)
}

func classHeadBefore(src []byte, from, at int, heads []string) string {
	for _, head := range heads {
		if at-len(head) >= from && string(src[at-len(head):at]) == head {
			return head
		}
	}
	return ""
}

func classHeadAfter(src []byte, at, limit int, heads []string) string {
	for _, head := range heads {
		if hasPrefixAt(src, at, limit, head) {
			return head
		}
	}
	return ""
}

func classBounded(src []byte, ln sourceLine, start, end int) bool {
	before := start == ln.start || isBlank(src[start-1]) || src[start-1] == '"'
	after := end == ln.end || isBlank(src[end]) || src[end] == '"'
	return before && after
}

func classRelationArrowTypo(b *Block, row Row) []diag.Diagnostic {
	_, dirty := errorStartIn(b, 0, len(b.Source)+1)
	var out []diag.Diagnostic
	for _, ln := range codeLines(b) {
		limit := ln.end
		if colon := bytes.IndexByte(b.Source[ln.start:ln.end], ':'); colon >= 0 {
			limit = ln.start + colon
		}
		if found, ok := classSingleLine(b, row, ln, limit); ok {
			out = append(out, found)
		} else if found, ok := classSpacedArrow(b, row, ln, limit, !dirty); ok {
			out = append(out, found)
		}
	}
	return out
}

func classSingleStroke(src []byte, ln sourceLine, i int) bool {
	c := src[i]
	if c != '-' && c != '.' {
		return false
	}
	if i > ln.start && src[i-1] == c {
		return false
	}
	if i+1 < ln.end && src[i+1] == c {
		return false
	}
	return !umlQuoted(src, ln.start, i)
}

func classSingleAt(b *Block, row Row, ln sourceLine, limit, i int) (diag.Diagnostic, bool) {
	src := b.Source
	if !classSingleStroke(src, ln, i) {
		return diag.Diagnostic{}, false
	}
	left := classHeadBefore(src, ln.start, i, classLeftHeads)
	right := classHeadAfter(src, i+1, limit, classRightHeads)
	if left == "" && right == "" {
		return diag.Diagnostic{}, false
	}
	start, end := i-len(left), i+1+len(right)
	if !classBounded(src, ln, start, end) {
		return diag.Diagnostic{}, false
	}
	if _, anchored := errorStartIn(b, i, ln.end+1); !anchored {
		return diag.Diagnostic{}, false
	}
	line := string([]byte{src[i], src[i]})
	found := diagnostic(row, row.Summary, source.Span{Start: start, End: end})
	found.Fixes = []diag.Fix{safeFix("Replace "+string(src[start:end])+" with "+left+line+right, replaceEdit(i, i+1, line))}
	return found, true
}

func classSingleLine(b *Block, row Row, ln sourceLine, limit int) (diag.Diagnostic, bool) {
	for i := ln.start; i < limit; i++ {
		if found, ok := classSingleAt(b, row, ln, limit, i); ok {
			return found, true
		}
	}
	return diag.Diagnostic{}, false
}

func classSpacedStroke(src []byte, ln sourceLine, i int) bool {
	c := src[i]
	if c != '-' && c != '.' {
		return false
	}
	if src[i+1] != c {
		return false
	}
	if i > ln.start && src[i-1] == c {
		return false
	}
	if i+2 < ln.end && src[i+2] == c {
		return false
	}
	return !umlQuoted(src, ln.start, i)
}

func classSpacedSpan(src []byte, ln sourceLine, limit, i int) (int, int, string, string, []diag.Edit, bool) {
	leftEnd := trimEnd(src, ln.start, i)
	rightStart := skipBlanks(src, i+2, limit)
	left := classHeadBefore(src, ln.start, leftEnd, classSpacedLeft)
	right := classHeadAfter(src, rightStart, limit, classSpacedRight)
	start, end := i, i+2
	var gaps []diag.Edit
	if left != "" {
		start = leftEnd - len(left)
		gaps = appendGap(gaps, leftEnd, i)
	}
	if right != "" {
		end = rightStart + len(right)
		gaps = appendGap(gaps, i+2, rightStart)
	}
	if len(gaps) == 0 {
		return 0, 0, "", "", nil, false
	}
	if !classBounded(src, ln, start, end) {
		return 0, 0, "", "", nil, false
	}
	return start, end, left, right, gaps, true
}

func classSpacedAt(b *Block, row Row, ln sourceLine, limit int, clean bool, i int) (diag.Diagnostic, bool) {
	src := b.Source
	if !classSpacedStroke(src, ln, i) {
		return diag.Diagnostic{}, false
	}
	start, end, left, right, gaps, ok := classSpacedSpan(src, ln, limit, i)
	if !ok {
		return diag.Diagnostic{}, false
	}
	found := diagnostic(row, row.Summary, source.Span{Start: start, End: end})
	if clean {
		found.Fixes = []diag.Fix{safeFix("Replace "+string(src[start:end])+" with "+left+string(src[i:i+2])+right, gaps...)}
	}
	return found, true
}

func classSpacedArrow(b *Block, row Row, ln sourceLine, limit int, clean bool) (diag.Diagnostic, bool) {
	for i := ln.start; i+1 < limit; i++ {
		if found, ok := classSpacedAt(b, row, ln, limit, clean, i); ok {
			return found, true
		}
	}
	return diag.Diagnostic{}, false
}

func appendGap(gaps []diag.Edit, start, end int) []diag.Edit {
	if start == end {
		return gaps
	}
	return append(gaps, replaceEdit(start, end, ""))
}

func classAngleGenericAt(src []byte, ln sourceLine) (int, int, bool) {
	at := skipBlanks(src, ln.start, ln.end)
	if !hasPrefixAt(src, at, ln.end, "class") {
		return 0, 0, false
	}
	name := skipBlanks(src, at+len("class"), ln.end)
	lt := name
	for lt < ln.end && strings.IndexByte(" \t<{[:~\"", src[lt]) < 0 {
		lt++
	}
	if name == at+len("class") || lt == name || lt == ln.end || src[lt] != '<' {
		return 0, 0, false
	}
	gt := bytes.IndexByte(src[lt+1:ln.end], '>')
	if gt <= 0 || bytes.ContainsAny(src[lt+1:lt+1+gt], "<~\"{") {
		return 0, 0, false
	}
	return lt, lt + 1 + gt, true
}

func classAngleGenerics(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, ln := range codeLines(b) {
		lt, gt, ok := classAngleGenericAt(b.Source, ln)
		if !ok {
			continue
		}
		if _, anchored := errorStartIn(b, lt, ln.end+1); !anchored {
			continue
		}
		inner := string(b.Source[lt+1 : gt])
		found := diagnostic(row, row.Summary, source.Span{Start: lt, End: gt + 1})
		found.Fixes = []diag.Fix{safeFix("Replace <"+inner+"> with ~"+inner+"~", replaceEdit(lt, lt+1, "~"), replaceEdit(gt, gt+1, "~"))}
		out = append(out, found)
	}
	return out
}
