package lint

import (
	"slices"
	"strconv"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	model "github.com/gosuda/elegant-mermaid/internal/model/block"
	"github.com/gosuda/elegant-mermaid/internal/source"
)

func blockNoBlocks(m *model.Model, row Row) []diag.Diagnostic {
	if m.Root == nil || !blockHasDeclaration(m.Root.Children) {
		return []diag.Diagnostic{diagnostic(row, row.Summary, source.Span{})}
	}
	return nil
}

func blockHasDeclaration(children []*model.Block) bool {
	for _, child := range children {
		if child.Type != "space" {
			return true
		}
	}
	return false
}

type blockRows struct {
	src       []byte
	row       Row
	edgeLines map[int]bool
	out       []diag.Diagnostic
}

func blockColumnsOverflow(src []byte, m *model.Model, row Row) []diag.Diagnostic {
	rows := blockRows{src: src, row: row, edgeLines: map[int]bool{}}
	for _, edge := range m.Edges {
		rows.edgeLines[blockLineStart(src, edge.StatementSpan.Start)] = true
	}
	rows.composite(m.Root)
	return rows.out
}

func (r *blockRows) composite(parent *model.Block) {
	if parent.Columns > 0 {
		r.overflows(parent)
	}
	for _, child := range parent.Children {
		if child.Type == "composite" {
			r.composite(child)
		}
	}
}

func (r *blockRows) overflows(parent *model.Block) {
	var lines []int
	widths := map[int]int64{}
	for _, child := range parent.Children {
		line := blockLineStart(r.src, child.IDSpan.Start)
		if _, seen := widths[line]; !seen {
			lines = append(lines, line)
		}
		widths[line] += int64(child.Span)
	}
	for _, line := range lines {
		if r.edgeLines[line] || widths[line] <= int64(parent.Columns) {
			continue
		}
		ln := lineAt(r.src, line)
		start := skipBlanks(r.src, ln.start, ln.end)
		message := "blocks on this line take " + strconv.FormatInt(widths[line], 10) + " columns, but columns is " + strconv.Itoa(int(parent.Columns))
		r.out = append(r.out, diagnostic(r.row, message, source.Span{Start: start, End: trimEnd(r.src, start, ln.end)}))
	}
}

func blockLineStart(src []byte, at int) int {
	for at > 0 && src[at-1] != '\n' && src[at-1] != '\r' {
		at--
	}
	return at
}

func blockUndefinedClasses(m *model.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, ref := range m.ClassRefs {
		if !slices.ContainsFunc(m.Classes, func(c model.ClassDef) bool { return c.ID == ref.Name }) {
			out = append(out, diagnostic(row, row.Summary, ref.Span))
		}
	}
	return out
}

var blockRuleNames = []string{"no-blocks", "columns-overflow", "undefined-class"}

func blockRuleDiagnostics(a *Analysis, row Row) []diag.Diagnostic {
	a.parseKind()
	switch row.Code {
	case "block/columns-overflow":
		return blockColumnsOverflow(a.Source, a.blockModel, row)
	case "block/undefined-class":
		return blockUndefinedClasses(a.blockModel, row)
	}
	return blockNoBlocks(a.blockModel, row)
}
