package lint

import (
	"bytes"
	"slices"
	"strings"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	"github.com/gosuda/elegant-mermaid/internal/gen"
)

const (
	byteOrderMark      = "\xEF\xBB\xBF"
	fence              = "---"
	markerPlaceholder  = "MARKER"
	headerPlaceholder  = "HEADER"
	commentMarker      = "%%"
	directiveClose     = "}%%"
	maxHeaderDistance  = 2
	minFuzzyHeaderSize = 4
)

func byteOrderMarkRule(b *Block, row Row) []diag.Diagnostic {
	if !bytes.HasPrefix(b.Source, []byte(byteOrderMark)) {
		return nil
	}
	d := diagnostic(row, row.Summary, spanAt(0, len(byteOrderMark)))
	d.Fixes = []diag.Fix{safeFix("Remove the byte order mark", replaceEdit(0, len(byteOrderMark), ""))}
	return []diag.Diagnostic{d}
}

func lineTerminator(src []byte, ln line) string {
	if ln.next > ln.end {
		return string(src[ln.end:ln.next])
	}
	return "\n"
}

func inlineComment(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, ln := range codeLines(b) {
		first := skipBlanks(b.Source, ln.start, ln.end)
		at := firstPairOutsideQuotes(b.Source, first, ln.end, commentMarker)
		if at <= first || containsOffset(b.Removed, at) || !errorFromHere(b, at, ln) {
			continue
		}
		d := diagnostic(row, strings.Replace(row.Summary, kindPlaceholder, b.Kind, 1), spanAt(at, ln.end))
		if at+2 >= ln.end || b.Source[at+2] != '{' {
			text := string(b.Source[ln.start:first]) + string(b.Source[at:trimEnd(b.Source, at, ln.end)]) + lineTerminator(b.Source, lineAt(b.Source, ln.start))
			d.Fixes = []diag.Fix{safeFix("Move the comment to its own line", replaceEdit(ln.start, ln.start, text), replaceEdit(trimEnd(b.Source, first, at), ln.end, ""))}
		}
		out = append(out, d)
	}
	return out
}

func firstPairOutsideQuotes(src []byte, from, limit int, pair string) int {
	quoted := false
	for i := from; i+1 < limit; i++ {
		switch {
		case src[i] == '"':
			quoted = !quoted
		case !quoted && src[i] == pair[0] && src[i+1] == pair[1]:
			return i
		}
	}
	return -1
}

func foreignMarker(src []byte, at, limit int) string {
	switch {
	case hasPrefixAt(src, at, limit, "//"):
		return "//"
	case at < limit && src[at] == '#' && (at+1 == limit || strings.IndexByte(" \t#!", src[at+1]) >= 0):
		return "#"
	}
	return ""
}

func foreignComment(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	lines := codeLines(b)
	for _, ln := range lines[min(1, len(lines)):] {
		first := skipBlanks(b.Source, ln.start, ln.end)
		marker := foreignMarker(b.Source, first, ln.end)
		if marker == "" || !errorFromHere(b, ln.start, ln) {
			continue
		}
		end := first + len(marker)
		d := diagnostic(row, strings.Replace(row.Summary, markerPlaceholder, marker, 1), spanAt(first, end))
		if end == ln.end || b.Source[end] != '{' {
			d.Fixes = []diag.Fix{safeFix("Replace "+marker+" with %%", replaceEdit(first, end, commentMarker))}
		}
		out = append(out, d)
	}
	return out
}

func bodyLines(b *Block, visit func(ln line, first int)) {
	for pos := b.BodyStart; pos < len(b.Source); {
		ln := lineAt(b.Source, pos)
		pos = ln.next
		visit(ln, skipBlanks(b.Source, ln.start, ln.end))
	}
}

var directiveNames = []string{"init", "initialize", "config", "wrap"}

func directiveAsComment(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	bodyLines(b, func(ln line, first int) {
		if !hasPrefixAt(b.Source, first, ln.end, commentMarker) {
			return
		}
		brace := skipBlanks(b.Source, first+2, ln.end)
		if brace == first+2 || brace == ln.end || b.Source[brace] != '{' {
			return
		}
		word := skipBlanks(b.Source, brace+1, ln.end)
		end := word
		for end < ln.end && isLetter(b.Source[end]) {
			end++
		}
		if slices.Contains(directiveNames, string(b.Source[word:end])) {
			out = append(out, diagnostic(row, row.Summary, spanAt(first, brace+1)))
		}
	})
	return out
}

func directiveUnterminated(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	bodyLines(b, func(ln line, first int) {
		if !hasPrefixAt(b.Source, first, ln.end, commentMarker+"{") || bytes.Contains(b.Source[first:], []byte(directiveClose)) {
			return
		}
		end := trimEnd(b.Source, first, ln.end)
		d := diagnostic(row, row.Summary, spanAt(first, end))
		body := b.Source[first+2 : end]
		balanced := bytes.Count(body, []byte("{")) == bytes.Count(body, []byte("}"))
		if balanced && body[len(body)-1] == '}' && errorFromHere(b, ln.start, sourceLine{start: ln.start, end: ln.end}) {
			d.Fixes = []diag.Fix{safeFix("Add %% after the closing brace", replaceEdit(end, end, commentMarker))}
		}
		out = append(out, d)
	})
	return out
}

func headerToken(src []byte, ln sourceLine) (int, int) {
	start := skipBlanks(src, ln.start, ln.end)
	end := start
	for end < ln.end && !isBlank(src[end]) && src[end] != ';' {
		end++
	}
	return start, end
}

func headerTexts() []string {
	var out []string
	for _, k := range gen.Kinds {
		for _, h := range k.Headers {
			out = append(out, h.Text)
		}
	}
	return out
}

func trimVersionSuffix(token string) string {
	at := strings.LastIndexByte(token, '-')
	if at < 0 || at+2 > len(token) || foldASCII(token[at+1]) != 'v' {
		return token
	}
	for i := at + 2; i < len(token); i++ {
		if !isDecimalDigit(token[i]) {
			return token
		}
	}
	if at+2 == len(token) {
		return token
	}
	return token[:at]
}

func headerDistance(a, b string) int {
	prev2 := make([]int, len(b)+1)
	prev := make([]int, len(b)+1)
	cur := make([]int, len(b)+1)
	for j := range prev {
		prev[j] = j
	}
	for i := 1; i <= len(a); i++ {
		cur[0] = i
		for j := 1; j <= len(b); j++ {
			cost := 1
			if foldASCII(a[i-1]) == foldASCII(b[j-1]) {
				cost = 0
			}
			cur[j] = min(prev[j]+1, cur[j-1]+1, prev[j-1]+cost)
			if i > 1 && j > 1 && foldASCII(a[i-1]) == foldASCII(b[j-2]) && foldASCII(a[i-2]) == foldASCII(b[j-1]) {
				cur[j] = min(cur[j], prev2[j-2]+1)
			}
		}
		prev2, prev, cur = prev, cur, prev2
	}
	return prev[len(b)]
}

func suggestHeader(token string) (string, bool, bool) {
	headers := headerTexts()
	for _, base := range []string{token, trimVersionSuffix(token)} {
		for _, h := range headers {
			if equalFoldASCII(base, h) {
				return h, true, true
			}
		}
	}
	if len(token) < minFuzzyHeaderSize {
		return "", false, false
	}
	best, found, unique := maxHeaderDistance+1, "", false
	for _, h := range headers {
		switch d := headerDistance(token, h); {
		case d < best:
			best, found, unique = d, h, true
		case d == best && h != found:
			unique = false
		}
	}
	return found, false, unique
}

func headerMisspelled(b *Block, row Row) []diag.Diagnostic {
	lines := codeLines(b)
	if b.Found || len(lines) == 0 || bytes.HasPrefix(b.Source, []byte(byteOrderMark)) {
		return nil
	}
	start, end := headerToken(b.Source, lines[0])
	token := string(b.Source[start:end])
	header, exact, ok := suggestHeader(token)
	if token == "" || !ok || token == header {
		return nil
	}
	message := strings.Replace(strings.Replace(row.Summary, tokenPlaceholder, token, 1), headerPlaceholder, header, 1)
	d := diagnostic(row, message, spanAt(start, end))
	if exact {
		d.Fixes = []diag.Fix{safeFix("Replace it with "+header, replaceEdit(start, end, header))}
	}
	return []diag.Diagnostic{d}
}

func isFenceLine(src []byte, ln line) bool {
	return string(src[ln.start:trimEnd(src, ln.start, ln.end)]) == fence
}

func noFrontmatter(b *Block) bool {
	return b.BodyStart == 0
}

func laterFence(src []byte, from int, indented bool) (line, bool) {
	for pos := from; pos < len(src); {
		ln := lineAt(src, pos)
		pos = ln.next
		start := ln.start
		if indented {
			start = skipBlanks(src, ln.start, ln.end)
		}
		if string(src[start:trimEnd(src, start, ln.end)]) == fence {
			return ln, true
		}
	}
	return line{}, false
}

func startsWithHeader(src []byte, ln line) bool {
	start, end := headerToken(src, sourceLine{start: ln.start, end: ln.end})
	token := string(src[start:end])
	for _, k := range gen.Kinds {
		for _, h := range k.Headers {
			if token == h.Text || h.Insensitive && equalFoldASCII(token, h.Text) {
				return true
			}
		}
	}
	return false
}

func frontmatterUnclosed(b *Block, row Row) []diag.Diagnostic {
	first := lineAt(b.Source, 0)
	if !noFrontmatter(b) || !isFenceLine(b.Source, first) {
		return nil
	}
	if _, closed := laterFence(b.Source, first.next, true); closed {
		return nil
	}
	d := diagnostic(row, row.Summary, spanAt(0, len(fence)))
	for pos := first.next; pos < len(b.Source); {
		ln := lineAt(b.Source, pos)
		pos = ln.next
		if startsWithHeader(b.Source, ln) {
			d.Fixes = []diag.Fix{safeFix("Insert a closing --- line", replaceEdit(ln.start, ln.start, fence+lineTerminator(b.Source, first)))}
			break
		}
	}
	return []diag.Diagnostic{d}
}

func frontmatterIndented(b *Block, row Row) []diag.Diagnostic {
	first := lineAt(b.Source, 0)
	open := skipBlanks(b.Source, first.start, first.end)
	if !noFrontmatter(b) || string(b.Source[open:trimEnd(b.Source, open, first.end)]) != fence {
		return nil
	}
	closing, ok := laterFence(b.Source, first.next, true)
	if !ok {
		return nil
	}
	closeStart := skipBlanks(b.Source, closing.start, closing.end)
	var edits []diag.Edit
	span := spanAt(closing.start, closeStart+len(fence))
	if open > first.start {
		edits = append(edits, replaceEdit(0, open, ""))
		span = spanAt(0, open+len(fence))
	}
	if closeStart > closing.start {
		edits = append(edits, replaceEdit(closing.start, closeStart, ""))
	}
	if len(edits) == 0 {
		return nil
	}
	d := diagnostic(row, row.Summary, span)
	d.Fixes = []diag.Fix{safeFix("Unindent the fences", edits...)}
	return []diag.Diagnostic{d}
}

func frontmatterMustBeFirst(b *Block, row Row) []diag.Diagnostic {
	if !noFrontmatter(b) {
		return nil
	}
	var comments strings.Builder
	pos := 0
	for pos < len(b.Source) {
		ln := lineAt(b.Source, pos)
		first := skipBlanks(b.Source, ln.start, ln.end)
		switch {
		case first == ln.end:
		case hasPrefixAt(b.Source, first, ln.end, commentMarker):
			comments.Write(b.Source[ln.start:ln.next])
		default:
			return mustBeFirstAt(b, row, ln, comments.String())
		}
		pos = ln.next
	}
	return nil
}

func mustBeFirstAt(b *Block, row Row, open line, comments string) []diag.Diagnostic {
	if open.start == 0 || !isFenceLine(b.Source, open) {
		return nil
	}
	closing, ok := laterFence(b.Source, open.next, false)
	if !ok {
		return nil
	}
	d := diagnostic(row, row.Summary, spanAt(open.start, open.start+len(fence)))
	if comments == "" || closing.next > closing.end {
		edits := []diag.Edit{replaceEdit(0, open.start, "")}
		if comments != "" {
			edits = append(edits, replaceEdit(closing.next, closing.next, comments))
		}
		d.Fixes = []diag.Fix{safeFix("Move the frontmatter to the first line", edits...)}
	}
	return []diag.Diagnostic{d}
}

var indentationKinds = []string{"mindmap", "kanban", "treeview", "treemap", "ishikawa"}

func mixedIndentation(b *Block, row Row) []diag.Diagnostic {
	if !slices.Contains(indentationKinds, b.Kind) {
		return nil
	}
	lines := codeLines(b)
	lines = lines[min(1, len(lines)):]
	var tabbed []sourceLine
	spaced := false
	for _, ln := range lines {
		indent := b.Source[ln.start:skipBlanks(b.Source, ln.start, ln.end)]
		spaced = spaced || bytes.IndexByte(indent, ' ') >= 0
		if bytes.IndexByte(indent, '\t') >= 0 {
			tabbed = append(tabbed, ln)
		}
	}
	if !spaced {
		return nil
	}
	out := make([]diag.Diagnostic, 0, len(tabbed))
	for _, ln := range tabbed {
		end := skipBlanks(b.Source, ln.start, ln.end)
		d := diagnostic(row, row.Summary, spanAt(ln.start, end))
		spaces := strings.ReplaceAll(string(b.Source[ln.start:end]), "\t", " ")
		d.Fixes = []diag.Fix{safeFix("Replace each tab with one space", replaceEdit(ln.start, end, spaces))}
		out = append(out, d)
	}
	return out
}

func equalFoldASCII(a, b string) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range len(a) {
		if foldASCII(a[i]) != foldASCII(b[i]) {
			return false
		}
	}
	return true
}
