package lint

import (
	"bytes"
	"strings"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	model "github.com/gosuda/elegant-mermaid/internal/model/er"
	"github.com/gosuda/elegant-mermaid/internal/source"
)

var (
	erLeftCardinalities  = []string{"|o", "||", "}o", "}|"}
	erRightCardinalities = []string{"o|", "||", "o{", "|{"}
	erLines              = []string{"--", "..", ".-", "-."}
)

func ERDuplicateAttribute(m *model.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, declaration := range m.Declarations {
		names := map[string]bool{}
		for _, attr := range m.Entities[declaration.Entity].Attributes[declaration.AttributeStart:declaration.AttributeEnd] {
			if names[attr.Name] {
				out = append(out, diagnostic(row, row.Summary, attr.NameSpan))
			}
			names[attr.Name] = true
		}
	}
	return out
}

func ERDuplicateEntity(m *model.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	seen := make([]bool, len(m.Entities))
	for _, declaration := range m.Declarations {
		if seen[declaration.Entity] {
			out = append(out, diagnostic(row, row.Summary, declaration.NameSpan))
		}
		seen[declaration.Entity] = true
	}
	return out
}

func ERStandaloneEntity(m *model.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	related := map[string]bool{}
	for _, relationship := range m.Relationships {
		related[relationship.From] = true
		related[relationship.To] = true
	}
	for _, declaration := range m.Declarations {
		if !related[m.Entities[declaration.Entity].ID] {
			out = append(out, diagnostic(row, row.Summary, declaration.NameSpan))
		}
	}
	return out
}

var erRuleNames = []string{
	"duplicate-attribute", "duplicate-entity", "standalone-entity",
	"label-double-in-double", "relationship-typo", "relationship-label-missing", "attribute-name-space",
}

func erRuleDiagnostics(a *Analysis, row Row) []diag.Diagnostic {
	switch row.Code {
	case "er/label-double-in-double":
		return umlLabelDoubleInDouble(&a.Block, row)
	case "er/relationship-typo":
		return erRelationshipTypo(&a.Block, row)
	case "er/relationship-label-missing":
		return erRelationshipLabelMissing(&a.Block, row)
	case "er/attribute-name-space":
		return erAttributeNameSpace(&a.Block, row)
	}
	a.parseKind()
	switch row.Code {
	case "er/duplicate-attribute":
		return ERDuplicateAttribute(a.erModel, row)
	case "er/duplicate-entity":
		return ERDuplicateEntity(a.erModel, row)
	case "er/standalone-entity":
		return ERStandaloneEntity(a.erModel, row)
	}
	return nil
}

func erCardinalityAt(src []byte, at, limit int, set []string) bool {
	for _, cardinality := range set {
		if hasPrefixAt(src, at, limit, cardinality) {
			return true
		}
	}
	return false
}

func erTypoAt(src []byte, start, limit int) int {
	for i := start; i+5 <= limit; i++ {
		c := src[i+2]
		if (c == '-' || c == '.') && erCardinalityAt(src, i, limit, erLeftCardinalities) && erCardinalityAt(src, i+3, limit, erRightCardinalities) {
			return i + 2
		}
	}
	return -1
}

func erRelationshipEnd(src []byte, start, limit int) int {
	for i := start; i+6 <= limit; i++ {
		if !erCardinalityAt(src, i, limit, erLeftCardinalities) || !erCardinalityAt(src, i+4, limit, erRightCardinalities) {
			continue
		}
		for _, line := range erLines {
			if hasPrefixAt(src, i+2, limit, line) {
				return i + 6
			}
		}
	}
	return -1
}

func erRelationshipTypo(b *Block, row Row) []diag.Diagnostic {
	src := b.Source
	var out []diag.Diagnostic
	for _, ln := range codeLines(b) {
		limit := ln.end
		if colon := bytes.IndexByte(src[ln.start:ln.end], ':'); colon >= 0 {
			limit = ln.start + colon
		}
		at := erTypoAt(src, ln.start, limit)
		if at < 0 || umlQuoted(src, ln.start, at) {
			continue
		}
		if _, anchored := errorStartIn(b, at, ln.end+1); !anchored {
			continue
		}
		line := string([]byte{src[at], src[at]})
		fixed := string(src[at-2:at]) + line + string(src[at+1:at+3])
		found := diagnostic(row, row.Summary, source.Span{Start: at - 2, End: at + 3})
		found.Fixes = []diag.Fix{safeFix("Replace "+string(src[at-2:at+3])+" with "+fixed, replaceEdit(at, at+1, line))}
		out = append(out, found)
	}
	return out
}

func erTargetEnd(src []byte, at, end int) int {
	if at < end && src[at] == '"' {
		if closing := bytes.IndexByte(src[at+1:end], '"'); closing >= 0 {
			return at + closing + 2
		}
		return at
	}
	for at < end && !isBlank(src[at]) && src[at] != ':' {
		at++
	}
	return at
}

func erRelationshipLabelMissing(b *Block, row Row) []diag.Diagnostic {
	src := b.Source
	var out []diag.Diagnostic
	for _, ln := range codeLines(b) {
		operator := erRelationshipEnd(src, ln.start, ln.end)
		if operator < 0 || umlQuoted(src, ln.start, operator) {
			continue
		}
		target := skipBlanks(src, operator, ln.end)
		targetEnd := erTargetEnd(src, target, ln.end)
		after := skipBlanks(src, targetEnd, ln.end)
		if targetEnd == target || after < ln.end && (src[after] != ':' || skipBlanks(src, after+1, ln.end) < ln.end) {
			continue
		}
		if _, anchored := errorStartIn(b, targetEnd, ln.end+1); !anchored {
			continue
		}
		first := skipBlanks(src, ln.start, ln.end)
		out = append(out, diagnostic(row, row.Summary, source.Span{Start: first, End: trimEnd(src, first, ln.end)}))
	}
	return out
}

func erAttributeKey(word string) bool {
	switch strings.TrimSuffix(word, ",") {
	case "PK", "FK", "UK":
		return true
	}
	return false
}

func erSpacedName(src []byte, first, last int) (source.Span, bool) {
	if bytes.IndexByte(src[first:last], '`') >= 0 {
		return source.Span{}, false
	}
	var words []source.Span
	for at := first; at < last; {
		end := at
		for end < last && !isBlank(src[end]) {
			end++
		}
		if src[at] == '"' || erAttributeKey(string(src[at:end])) {
			break
		}
		words = append(words, source.Span{Start: at, End: end})
		at = skipBlanks(src, end, last)
	}
	if len(words) < 3 || len(words)%2 == 0 {
		return source.Span{}, false
	}
	return source.Span{Start: words[1].Start, End: words[len(words)-1].End}, true
}

func erAnchoredNames(b *Block, row Row, names []source.Span, blockEnd int) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, name := range names {
		if _, anchored := errorStartIn(b, name.Start, blockEnd+1); anchored {
			out = append(out, diagnostic(row, row.Summary, name))
		}
	}
	return out
}

func erAttributeNameSpace(b *Block, row Row) []diag.Diagnostic {
	src := b.Source
	var out []diag.Diagnostic
	var names []source.Span
	inBlock := false
	for _, ln := range codeLines(b) {
		first := skipBlanks(src, ln.start, ln.end)
		last := trimEnd(src, first, ln.end)
		switch {
		case !inBlock:
			inBlock, names = src[last-1] == '{', nil
		case src[first] == '}':
			out = append(out, erAnchoredNames(b, row, names, ln.end)...)
			inBlock = false
		default:
			if name, ok := erSpacedName(src, first, last); ok {
				names = append(names, name)
			}
		}
	}
	if inBlock {
		out = append(out, erAnchoredNames(b, row, names, len(src))...)
	}
	return out
}
