package lint

import (
	"bytes"
	"strconv"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	model "github.com/gosuda/elegant-mermaid/internal/model/sankey"
	"github.com/gosuda/elegant-mermaid/internal/source"
)

func sankeyLint(m *model.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	seen := make(map[[2]int]bool)
	for _, link := range m.Links {
		key := [2]int{link.Source, link.Target}
		match := row.Code == "sankey/non-positive-value" && link.Value.Kind == model.ValueFinite && link.Value.Thousandths <= 0 ||
			row.Code == "sankey/duplicate-link" && seen[key] ||
			row.Code == "sankey/self-loop" && link.Source == link.Target
		if match {
			out = append(out, diagnostic(row, row.Summary, link.Span))
		}
		seen[key] = true
	}
	return out
}

var sankeyRuleNames = []string{"non-positive-value", "duplicate-link", "self-loop", "csv-quote"}

func sankeyRuleDiagnostics(a *Analysis, row Row) []diag.Diagnostic {
	if row.Code == "sankey/csv-quote" {
		return sankeyCSVQuote(&a.Block, row)
	}
	a.parseKind()
	return sankeyLint(a.sankeyModel, row)
}

const sankeyFields = 3

type sankeyRecords struct {
	b       *Block
	row     Row
	quoted  bool
	line    int
	start   int
	fields  int
	pending []diag.Diagnostic
	out     []diag.Diagnostic
}

func sankeyCSVQuote(b *Block, row Row) []diag.Diagnostic {
	s := sankeyRecords{b: b, row: row}
	for _, ln := range codeLines(b) {
		if ln.start >= b.Header.End {
			s.scan(ln.start, ln.end)
		}
	}
	return s.out
}

func (s *sankeyRecords) scan(start, end int) {
	if !s.quoted {
		s.line, s.start, s.fields, s.pending = start, skipBlanks(s.b.Source, start, end), 0, nil
	}
	for at := start; ; at++ {
		if !s.quoted {
			at = s.openField(at, end)
		}
		if s.quoted {
			if at = s.closeQuote(at, end); s.quoted {
				return
			}
			at = s.afterQuote(at, end)
		}
		s.fields++
		if at >= end {
			s.finish(end)
			return
		}
	}
}

func (s *sankeyRecords) openField(at, end int) int {
	src := s.b.Source
	first := skipBlanks(src, at, end)
	if first < end && src[first] == '"' {
		if first > at {
			s.flag("blanks outside the quotes of a field", at, first)
		}
		s.quoted = true
		return first + 1
	}
	stop := first
	for stop < end && src[stop] != ',' {
		stop++
	}
	if bytes.IndexByte(src[first:stop], '"') >= 0 {
		field := trimEnd(src, first, stop)
		s.flag("the unquoted field "+string(src[first:field])+" contains a quote", first, field)
	}
	return stop
}

func (s *sankeyRecords) closeQuote(at, end int) int {
	src := s.b.Source
	for at < end {
		if src[at] != '"' {
			at++
			continue
		}
		if at+1 < end && src[at+1] == '"' {
			at += 2
			continue
		}
		s.quoted = false
		return at + 1
	}
	return end
}

func (s *sankeyRecords) afterQuote(at, end int) int {
	src := s.b.Source
	blanks := at
	at = skipBlanks(src, at, end)
	if at > blanks && (at == end || src[at] == ',') {
		s.flag("blanks outside the quotes of a field", blanks, at)
	}
	for at < end && src[at] != ',' {
		at++
	}
	return at
}

func (s *sankeyRecords) flag(message string, start, end int) {
	s.pending = append(s.pending, diagnostic(s.row, message, source.Span{Start: start, End: end}))
}

func (s *sankeyRecords) finish(end int) {
	if s.fields > sankeyFields {
		message := "the line has " + strconv.Itoa(s.fields) + " fields, but a sankey link has " + strconv.Itoa(sankeyFields)
		record := diagnostic(s.row, message, source.Span{Start: s.start, End: trimEnd(s.b.Source, s.start, end)})
		s.pending = append([]diag.Diagnostic{record}, s.pending...)
	}
	if _, anchored := errorStartIn(s.b, s.line, end+1); anchored {
		s.out = append(s.out, s.pending...)
	}
}
