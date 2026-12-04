package lint

import (
	"bytes"
	"slices"
	"strings"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	"github.com/gosuda/elegant-mermaid/internal/source"
)

const (
	codeMixedBrackets = "flowchart/node-mixed-brackets"
	strokeBytes       = "-=."
)

var upperDirections = []string{"TB", "TD", "BT", "RL", "LR"}

var labelBrackets = [][2]string{
	{"(((", ")))"}, {"((", "))"}, {"([", "])"}, {"[[", "]]"}, {"[(", ")]"}, {"{{", "}}"}, {"[/", "/]"},
	{"[\\", "\\]"}, {"(-", "-)"}, {"[", "]"}, {"(", ")"}, {"{", "}"}, {">", "]"}, {"|", "|"},
}

type labelState struct {
	depth  int
	quoted bool
	piped  bool
}

func (s *labelState) bare() bool {
	return s.depth == 0 && !s.quoted && !s.piped
}

func (s *labelState) step(c byte) {
	switch {
	case s.quoted:
		s.quoted = c != '"'
	case c == '"':
		s.quoted = true
	case c == '[' || c == '(' || c == '{':
		s.depth++
	case c == ']' || c == ')' || c == '}':
		s.depth = max(s.depth-1, 0)
	case c == '|' && s.depth == 0:
		s.piped = !s.piped
	}
}

func lineAround(src []byte, at int) (int, int) {
	start := at
	for start > 0 && src[start-1] != '\n' && src[start-1] != '\r' {
		start--
	}
	return start, lineAt(src, at).end
}

func anchoredBefore(b *Block, lines []sourceLine, i, from int) bool {
	to := len(b.Source) + 1
	if i+1 < len(lines) {
		to = lines[i+1].start
	}
	_, ok := errorStartIn(b, from, to)
	return ok
}

func quoteFix(title string, src []byte, span source.Span) []diag.Fix {
	return []diag.Fix{safeFix(title, replaceEdit(span.Start, span.End, "\""+string(src[span.Start:span.End])+"\""))}
}

func preferFlowchart(b *Block, row Row) []diag.Diagnostic {
	if b.Token != "graph" {
		return nil
	}
	return []diag.Diagnostic{diagnostic(row, row.Summary, b.Header)}
}

func requireDirection(b *Block, row Row) []diag.Diagnostic {
	at := skipBlanks(b.Source, b.Header.End, len(b.Source))
	if at < len(b.Source) && !strings.ContainsRune("\r\n;", rune(b.Source[at])) {
		return nil
	}
	return []diag.Diagnostic{diagnostic(row, row.Summary, b.Header)}
}

func strokeStart(src []byte, lineStart, at int) bool {
	return (src[at] == '-' || src[at] == '=') && (at == lineStart || !strings.ContainsRune("-=.<", rune(src[at-1])))
}

func spacedArrows(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	lines := codeLines(b)
	for i, ln := range lines {
		var s labelState
		for at := ln.start; at < ln.end; at++ {
			if s.bare() && strokeStart(b.Source, ln.start, at) {
				if span, joined, ok := spacedArrowAt(b.Source, at, ln.end); ok && anchoredBefore(b, lines, i, at) {
					d := diagnostic(row, row.Summary, span)
					if joined != "" {
						d.Fixes = []diag.Fix{safeFix("Join the arrow", replaceEdit(span.Start, span.End, joined))}
					}
					out = append(out, d)
					at = span.End - 1
				}
			}
			s.step(b.Source[at])
		}
	}
	return out
}

func spacedArrowAt(src []byte, at, end int) (source.Span, string, bool) {
	strokes, runs, split, mixed := 0, 0, false, false
	for i := at; ; runs++ {
		for ; i < end && (src[i] == '-' || src[i] == '='); i++ {
			strokes++
			mixed = mixed || src[i] != src[at]
		}
		next := skipBlanks(src, i, end)
		split = split || next > i
		switch {
		case next < end && src[next] == '>':
			if strokes < 2 || !split && !mixed {
				return source.Span{}, "", false
			}
			joined := ""
			if !mixed && (strokes == 2 || runs == 0) {
				joined = strings.Repeat(string(src[at]), strokes) + ">"
			}
			return source.Span{Start: at, End: next + 1}, joined, true
		case next == i || next == end || src[next] != '-' && src[next] != '=':
			return source.Span{}, "", false
		}
		i = next
	}
}

func reversedArrows(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	lines := codeLines(b)
	for i, ln := range lines {
		var s labelState
		for at := ln.start; at < ln.end; at++ {
			if s.bare() && b.Source[at] == '<' && (at == ln.start || !strings.ContainsRune(strokeBytes+"<", rune(b.Source[at-1]))) {
				if end, ok := reversedArrowAt(b.Source, at, ln.end); ok && anchoredBefore(b, lines, i, at) {
					out = append(out, diagnostic(row, row.Summary, source.Span{Start: at, End: end}))
				}
			}
			s.step(b.Source[at])
		}
	}
	return out
}

func reversedArrowAt(src []byte, at, end int) (int, bool) {
	run := at + 1
	for run < end && strings.ContainsRune(strokeBytes, rune(src[run])) {
		run++
	}
	if run-at-1 < 2 || run < end && src[run] == '>' {
		return 0, false
	}
	for k := run + 1; k < end; k++ {
		if src[k] == '>' && strings.ContainsRune(strokeBytes, rune(src[k-1])) {
			return 0, false
		}
	}
	return run, true
}

func errorsAt(b *Block, accept func(c byte) bool) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, d := range b.Syntax {
		if d.Severity == diag.SeverityError && d.Span.Start < len(b.Source) && accept(b.Source[d.Span.Start]) {
			out = append(out, d)
		}
	}
	return out
}

func quotedLabels(b *Block, row Row, title string, anchors []diag.Diagnostic, find func(src []byte, at int) (source.Span, bool)) []diag.Diagnostic {
	var out []diag.Diagnostic
	seen := map[int]bool{}
	for _, anchor := range anchors {
		label, ok := find(b.Source, anchor.Span.Start)
		if !ok || seen[label.Start] {
			continue
		}
		seen[label.Start] = true
		d := diagnostic(row, row.Summary, label)
		if !bytes.ContainsAny(b.Source[label.Start:label.End], `"\`) {
			d.Fixes = quoteFix(title, b.Source, label)
		}
		out = append(out, d)
	}
	return out
}

func pipedEdgeLabels(b *Block, row Row) []diag.Diagnostic {
	anchors := errorsAt(b, func(c byte) bool { return c == '|' })
	return quotedLabels(b, row, "Quote the edge label", anchors, pipedLabel)
}

func linkEndsBefore(src []byte, lineStart, pipe int) bool {
	k := pipe - 1
	for k >= lineStart && isBlank(src[k]) {
		k--
	}
	if k < lineStart {
		return false
	}
	switch src[k] {
	case '>', '-', '=', '.':
		return true
	case 'o', 'x':
		return k > lineStart && strings.ContainsRune(strokeBytes, rune(src[k-1]))
	}
	return false
}

func pipedLabel(src []byte, at int) (source.Span, bool) {
	start, end := lineAround(src, at)
	var s labelState
	open, inner := -1, false
	for i := start; i < at; i++ {
		if src[i] == '|' && s.depth == 0 && !s.quoted {
			if linkEndsBefore(src, start, i) {
				open, inner = i, false
			} else {
				inner = inner || open >= 0
			}
		}
		s.step(src[i])
	}
	if open < 0 || !inner || s.depth != 0 || s.quoted {
		return source.Span{}, false
	}
	closing := at
	for {
		k := closing + 1
		for k < end && !strings.ContainsRune(" \t|;&-=>.", rune(src[k])) {
			k++
		}
		if k >= end || src[k] != '|' {
			return source.Span{Start: open + 1, End: closing}, true
		}
		closing = k
	}
}

func dashedEdgeLabels(b *Block, row Row) []diag.Diagnostic {
	anchors := errorsAt(b, func(c byte) bool { return c == '-' || c == '=' })
	return quotedLabels(b, row, "Quote the edge label", anchors, dashedLabel)
}

func strokeRun(src []byte, at, end int, stroke byte) int {
	n := 0
	for at+n < end && src[at+n] == stroke {
		n++
	}
	return n
}

func edgeTextOpener(src []byte, lineStart, at, end int, stroke byte) bool {
	return at > lineStart && isBlank(src[at-1]) && strokeRun(src, at, end, stroke) == 2 && at+2 < end && isBlank(src[at+2])
}

func closesEdgeText(src []byte, after, end, run int) bool {
	if run >= 3 || after < end && src[after] == '>' {
		return true
	}
	return after < end && (src[after] == 'x' || src[after] == 'o') && (after+1 == end || isBlank(src[after+1]))
}

func dashedLabel(src []byte, at int) (source.Span, bool) {
	stroke := src[at]
	start, end := lineAround(src, at)
	inner := strokeRun(src, at, end, stroke)
	if inner < 2 || at > start && src[at-1] == stroke {
		return source.Span{}, false
	}
	var s labelState
	open := -1
	for i := start; i < at; i++ {
		if s.bare() && edgeTextOpener(src, start, i, end, stroke) {
			open = i + 2
		}
		s.step(src[i])
	}
	if open < 0 || !s.bare() {
		return source.Span{}, false
	}
	for i := at + inner; i < end; i++ {
		if src[i] != stroke {
			continue
		}
		run := strokeRun(src, i, end, stroke)
		if closesEdgeText(src, i+run, end, run) {
			from := skipBlanks(src, open, i)
			return source.Span{Start: from, End: trimEnd(src, from, i)}, true
		}
		i += run - 1
	}
	return source.Span{}, false
}

func bracketedLabels(b *Block, row Row) []diag.Diagnostic {
	var anchors []diag.Diagnostic
	for _, d := range b.Syntax {
		if d.Code == codeMixedBrackets && d.Span.Start < len(b.Source) && strings.ContainsRune("()[]{}|", rune(b.Source[d.Span.Start])) {
			anchors = append(anchors, d)
		}
	}
	return quotedLabels(b, row, "Quote the node label", anchors, bracketedLabel)
}

func bracketAt(src []byte, at int) ([2]string, bool) {
	for _, pair := range labelBrackets {
		if hasPrefixAt(src, at, len(src), pair[0]) {
			return pair, true
		}
	}
	return [2]string{}, false
}

func labelOpening(src []byte, at int) (int, [2]string, bool) {
	start, end := lineAround(src, at)
	for i := start; i <= at && i < end; i++ {
		if src[i] == '>' && i > start && strings.ContainsRune(strokeBytes, rune(src[i-1])) {
			continue
		}
		pair, ok := bracketAt(src, i)
		if !ok {
			continue
		}
		offset := bytes.Index(src[i+len(pair[0]):end], []byte(pair[1]))
		if finish := i + len(pair[0]) + offset + len(pair[1]); offset >= 0 && finish <= at {
			i = finish - 1
			continue
		}
		return i, pair, true
	}
	return 0, [2]string{}, false
}

func openerOf(c byte) byte {
	switch c {
	case ')':
		return '('
	case ']':
		return '['
	}
	return '{'
}

func labelCloser(src []byte, from, end int, closer string) (int, bool) {
	var nested []byte
	for i := from; i < end; i++ {
		if len(nested) == 0 && hasPrefixAt(src, i, end, closer) {
			return i, true
		}
		switch c := src[i]; c {
		case '(', '[', '{':
			nested = append(nested, c)
		case ')', ']', '}':
			if len(nested) == 0 || nested[len(nested)-1] != openerOf(c) {
				return 0, false
			}
			nested = nested[:len(nested)-1]
		}
	}
	return 0, false
}

func bracketedLabel(src []byte, at int) (source.Span, bool) {
	open, pair, ok := labelOpening(src, at)
	if !ok || pair[0] == "|" {
		return source.Span{}, false
	}
	start := open + len(pair[0])
	_, end := lineAround(src, at)
	closer, ok := labelCloser(src, start, end, pair[1])
	if !ok || at < start || at >= closer {
		return source.Span{}, false
	}
	return source.Span{Start: start, End: closer}, true
}

func directionCase(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	if d, ok := lowercaseDirection(b, row, b.Header.End); ok {
		out = append(out, d)
	}
	for _, ln := range codeLines(b) {
		first := skipBlanks(b.Source, ln.start, ln.end)
		if hasPrefixAt(b.Source, first, ln.end, "direction") {
			if d, ok := lowercaseDirection(b, row, first+len("direction")); ok {
				out = append(out, d)
			}
		}
	}
	return out
}

func lowercaseDirection(b *Block, row Row, after int) (diag.Diagnostic, bool) {
	end := lineAt(b.Source, after).end
	start := skipBlanks(b.Source, after, end)
	stop := start
	for stop < end && isLetterByte(b.Source[stop]) {
		stop++
	}
	if start == after || stop == start || stop < end && !isBlank(b.Source[stop]) && b.Source[stop] != ';' {
		return diag.Diagnostic{}, false
	}
	word := string(b.Source[start:stop])
	upper := strings.ToUpper(word)
	if upper == word || !slices.Contains(upperDirections, upper) {
		return diag.Diagnostic{}, false
	}
	if _, anchored := errorStartIn(b, start, stop); !anchored {
		return diag.Diagnostic{}, false
	}
	d := diagnostic(row, row.Summary, source.Span{Start: start, End: stop})
	d.Fixes = []diag.Fix{safeFix("Write the direction in uppercase", replaceEdit(start, stop, upper))}
	return d, true
}

func isLetterByte(c byte) bool {
	return c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z'
}
