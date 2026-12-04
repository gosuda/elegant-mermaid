package lint

import (
	"bytes"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	model "github.com/gosuda/elegant-mermaid/internal/model/mindmap"
	"github.com/gosuda/elegant-mermaid/internal/source"
)

func mindmapDuplicateSibling(m *model.Model, row Row) []diag.Diagnostic {
	type key struct {
		parent int
		label  string
	}
	seen := make(map[key]bool)
	var out []diag.Diagnostic
	for _, n := range m.Nodes {
		k := key{n.Parent, n.Label}
		if n.Parent != model.NoParent && seen[k] {
			out = append(out, diagnostic(row, row.Summary, n.Span))
		}
		seen[k] = true
	}
	return out
}

func mindmapNoNodes(m *model.Model, row Row) []diag.Diagnostic {
	if len(m.Nodes) == 0 {
		return []diag.Diagnostic{diagnostic(row, row.Summary, source.Span{})}
	}
	return nil
}

func mindmapDeepNesting(m *model.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, n := range m.Nodes {
		depth, parent := 1, n.Parent
		for parent >= 0 && parent < len(m.Nodes) && depth <= len(m.Nodes) {
			depth++
			parent = m.Nodes[parent].Parent
		}
		if depth > 5 {
			out = append(out, diagnostic(row, row.Summary, n.Span))
		}
	}
	return out
}

func mindmapInconsistentIndent(m *model.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, parent := range m.Nodes {
		if len(parent.Children) == 0 {
			continue
		}
		first := m.Nodes[parent.Children[0]]
		for _, child := range parent.Children[1:] {
			if n := m.Nodes[child]; n.Level != first.Level {
				d := diagnostic(row, row.Summary, n.Span)
				d.Related = []diag.Related{{Span: first.Span, Message: "first sibling indented here"}}
				out = append(out, d)
			}
		}
	}
	return out
}

var mindmapShapes = [...]struct{ open, close string }{
	{"-)", "(-"}, {"(-", "-)"}, {"))", "(("}, {")", "("}, {"((", "))"}, {"{{", "}}"}, {"(", ")"}, {"[", "]"},
}

func mindmapLabelNeedsQuotes(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, ln := range codeLines(b) {
		from, to, ok := mindmapBareLabel(b.Source, ln)
		if !ok {
			continue
		}
		if _, anchored := errorStartIn(b, from, ln.end+1); !anchored {
			continue
		}
		d := diagnostic(row, row.Summary, source.Span{Start: from, End: to})
		quoted := "\"" + string(b.Source[from:to]) + "\""
		d.Fixes = []diag.Fix{safeFix("Wrap the label in double quotes", replaceEdit(from, to, quoted))}
		out = append(out, d)
	}
	return out
}

func mindmapBareLabel(src []byte, ln sourceLine) (int, int, bool) {
	end := trimEnd(src, ln.start, ln.end)
	first := skipBlanks(src, ln.start, end)
	at := first + bytes.IndexAny(src[first:end], "([){}")
	if at < first || bytes.HasPrefix(src[first:end], []byte("::")) {
		return 0, 0, false
	}
	for _, shape := range mindmapShapes {
		if !bytes.HasPrefix(src[at:end], []byte(shape.open)) {
			continue
		}
		from, to := at+len(shape.open), end-len(shape.close)
		if to <= from || !bytes.HasSuffix(src[from:end], []byte(shape.close)) {
			return 0, 0, false
		}
		label := src[from:to]
		ok := !bytes.ContainsAny(label, "\"`") && bytes.ContainsAny(label, ")](}") && balancedBrackets(label)
		return from, to, ok
	}
	return 0, 0, false
}

func balancedBrackets(text []byte) bool {
	var open []byte
	for _, c := range text {
		switch c {
		case '(', '[', '{':
			open = append(open, c)
		case ')', ']', '}':
			if len(open) == 0 || open[len(open)-1] != openerOf(c) {
				return false
			}
			open = open[:len(open)-1]
		}
	}
	return len(open) == 0
}

func openerOf(closer byte) byte {
	switch closer {
	case ')':
		return '('
	case ']':
		return '['
	}
	return '{'
}

var mindmapRuleNames = []string{"duplicate-sibling", "no-nodes", "deep-nesting", "inconsistent-indent", "label-needs-quotes"}

func mindmapRuleDiagnostics(a *Analysis, row Row) []diag.Diagnostic {
	if row.Code == "mindmap/label-needs-quotes" {
		return mindmapLabelNeedsQuotes(&a.Block, row)
	}
	a.parseKind()
	switch row.Code {
	case "mindmap/duplicate-sibling":
		return mindmapDuplicateSibling(a.mindmapModel, row)
	case "mindmap/no-nodes":
		return mindmapNoNodes(a.mindmapModel, row)
	case "mindmap/deep-nesting":
		return mindmapDeepNesting(a.mindmapModel, row)
	case "mindmap/inconsistent-indent":
		return mindmapInconsistentIndent(a.mindmapModel, row)
	}
	return nil
}
