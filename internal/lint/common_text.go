package lint

import (
	"fmt"
	"slices"
	"strings"
	"unicode/utf8"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	"github.com/gosuda/elegant-mermaid/internal/source"
)

const (
	charPlaceholder   = "CHAR"
	entityPlaceholder = "ENTITY"
	tokenPlaceholder  = "TOKEN"
	kindSequence      = "sequence"
)

func withValue(row Row, placeholder, value string) string {
	return strings.Replace(row.Summary, placeholder, value, 1)
}

func charName(r rune, name string) string {
	return fmt.Sprintf("U+%04X %s", r, name)
}

func spanAt(start, end int) source.Span {
	return source.Span{Start: start, End: end}
}

func errorFromHere(b *Block, at int, ln sourceLine) bool {
	_, found := errorStartIn(b, at, ln.end+1)
	return found
}

func codeRunes(b *Block, visit func(r rune, at, size int, ln sourceLine)) {
	for _, ln := range codeLines(b) {
		for i := ln.start; i < ln.end; {
			r, size := utf8.DecodeRune(b.Source[i:ln.end])
			if !containsOffset(b.Removed, i) {
				visit(r, i, size, ln)
			}
			i += size
		}
	}
}

func invisibleCharacter(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	codeRunes(b, func(r rune, at, size int, ln sourceLine) {
		name, ok := invisibles[r]
		if !ok || at == 0 && r == '\uFEFF' {
			return
		}
		d := diagnostic(row, withValue(row, charPlaceholder, charName(r, name)), spanAt(at, at+size))
		if errorFromHere(b, at, ln) {
			d.Fixes = []diag.Fix{safeFix("Delete the invisible character", replaceEdit(at, at+size, ""))}
		}
		out = append(out, d)
	})
	return out
}

func nonstandardSpace(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	codeRunes(b, func(r rune, at, size int, _ sourceLine) {
		name, ok := nonstandardSpaces[r]
		if _, anchored := errorStartIn(b, at, at+size); !ok || !anchored {
			return
		}
		d := diagnostic(row, withValue(row, charPlaceholder, charName(r, name)), spanAt(at, at+size))
		d.Fixes = []diag.Fix{safeFix("Replace it with a space", replaceEdit(at, at+size, " "))}
		out = append(out, d)
	})
	return out
}

func tokenBounds(src []byte, at, size int, ln sourceLine) (int, int) {
	start, end := at, at+size
	for start > ln.start && !isBlank(src[start-1]) {
		start--
	}
	for end < ln.end && !isBlank(src[end]) {
		end++
	}
	return start, end
}

func isASCIIAlnum(src []byte, at int) bool {
	return at >= 0 && at < len(src) && isAlnumByte(src[at])
}

func insideWord(src []byte, at, size int) bool {
	return isASCIIAlnum(src, at-1) && isASCIIAlnum(src, at+size)
}

func lookalikeReplacement(kind string, r rune, ascii string) string {
	if kind != kindSequence {
		return ascii
	}
	switch r {
	case '\u2192', '\u27F6', '\u2794', '\u279C':
		return "->>"
	case '\u21D2', '\u27F9', '\u2194':
		return ""
	}
	return ascii
}

func lookalikePunctuation(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	codeRunes(b, func(r rune, at, size int, ln sourceLine) {
		l, ok := lookalikes[r]
		if !ok || curlyQuoteFamily(r) != 0 && insideWord(b.Source, at, size) {
			return
		}
		start, end := tokenBounds(b.Source, at, size, ln)
		if _, anchored := errorStartIn(b, start, end+1); !anchored {
			return
		}
		d := diagnostic(row, withValue(row, charPlaceholder, charName(r, l.name)), spanAt(at, at+size))
		if text := lookalikeReplacement(b.Kind, r, l.ascii); text != "" {
			d.Fixes = []diag.Fix{safeFix("Replace it with "+text, replaceEdit(at, at+size, text))}
		}
		out = append(out, d)
	})
	return out
}

func curlyQuoteFamily(r rune) byte {
	switch r {
	case '\u201C', '\u201D', '\u201E', '\u201F':
		return '"'
	case '\u2018', '\u2019', '\u201A', '\u201B':
		return '\''
	}
	return 0
}

func isLabelOpener(c byte) bool { return c == '[' || c == '(' || c == '{' || c == '|' }

func isLabelCloser(c byte) bool { return c == ']' || c == ')' || c == '}' || c == '|' }

func closingCurlyQuote(src []byte, from, limit int, family byte) (int, bool) {
	for i := from; i < limit; {
		r, size := utf8.DecodeRune(src[i:limit])
		if curlyQuoteFamily(r) == family && i+size < limit && isLabelCloser(src[i+size]) {
			return i + size, true
		}
		i += size
	}
	return 0, false
}

func smartQuoteDelimiters(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, ln := range codeLines(b) {
		if errorFromHere(b, ln.start, ln) {
			continue
		}
		for i := ln.start; i+1 < ln.end; i++ {
			if !isLabelOpener(b.Source[i]) || containsOffset(b.Removed, i) {
				continue
			}
			r, size := utf8.DecodeRune(b.Source[i+1 : ln.end])
			family := curlyQuoteFamily(r)
			if family == 0 {
				continue
			}
			end, ok := closingCurlyQuote(b.Source, i+1+size, ln.end, family)
			if !ok {
				continue
			}
			out = append(out, diagnostic(row, row.Summary, spanAt(i+1, end)))
			i = end - 1
		}
	}
	return out
}

func codeBytes(b *Block, want byte, visit func(at int, ln sourceLine) int) {
	for _, ln := range codeLines(b) {
		for i := ln.start; i < ln.end; i++ {
			if b.Source[i] != want || containsOffset(b.Removed, i) {
				continue
			}
			if next := visit(i, ln); next > i {
				i = next - 1
			}
		}
	}
}

func isHexColor(name string) bool {
	switch len(name) {
	case 3, 4, 6, 8:
	default:
		return false
	}
	for i := range len(name) {
		if !isHexDigit(name[i]) {
			return false
		}
	}
	return true
}

func afterAmpersand(src []byte, at int) bool {
	return at > 0 && src[at-1] == '&'
}

func unknownEntity(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	report := func(code string, at, end int) {
		out = append(out, diagnostic(row, withValue(row, entityPlaceholder, code), spanAt(at, end)))
	}
	codeBytes(b, '#', func(at int, _ sourceLine) int {
		name, end, ok := mermaidEntity(b.Source, at)
		if !ok || afterAmpersand(b.Source, at) {
			return at
		}
		if code := "#" + name + ";"; !entityDecodes(code) && !isHexColor(name) {
			report(code, at, end)
		}
		return end
	})
	codeBytes(b, '&', func(at int, _ sourceLine) int {
		text, end, ok := htmlEntity(b.Source, at)
		if !ok {
			return at
		}
		if code := "&" + text + ";"; !entityDecodes(code) {
			report(code, at, end)
		}
		return end
	})
	return out
}

var commonEntityNames = []string{
	"quot", "amp", "lt", "gt", "nbsp", "apos", "num", "semi", "colon", "lpar", "rpar",
	"lsqb", "rsqb", "lbrack", "rbrack", "lcub", "rcub", "lbrace", "rbrace", "verbar", "vert",
	"copy", "reg", "trade", "hearts", "infin", "larr", "rarr", "harr", "uarr", "darr",
	"mdash", "ndash", "hellip", "laquo", "raquo", "ldquo", "rdquo", "lsquo", "rsquo",
	"bull", "middot", "deg", "plusmn", "times", "divide", "ne", "le", "ge", "euro",
	"pound", "yen", "cent", "sect", "para", "check", "cross",
}

func isLetter(c byte) bool { return c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' }

func entityMissingSemicolon(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, opener := range []byte{'#', '&'} {
		codeBytes(b, opener, func(at int, ln sourceLine) int {
			end := at + 1
			for end < ln.end && isLetter(b.Source[end]) {
				end++
			}
			if afterAmpersand(b.Source, at) || end < ln.end && (isWordByte(b.Source[end]) || b.Source[end] == ';') {
				return at
			}
			name := string(b.Source[at+1 : end])
			if slices.Contains(commonEntityNames, name) {
				out = append(out, diagnostic(row, withValue(row, entityPlaceholder, string(opener)+name), spanAt(at, end)))
			}
			return end
		})
	}
	return out
}

func htmlEntityRule(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	codeBytes(b, '&', func(at int, _ sourceLine) int {
		text, end, ok := htmlEntity(b.Source, at)
		if !ok || text[0] != '#' {
			return at
		}
		if code := "&" + text + ";"; entityDecodes(code) {
			out = append(out, diagnostic(row, withValue(row, entityPlaceholder, code), spanAt(at, end)))
		}
		return end
	})
	return out
}

func backslashEntity(c byte) string {
	switch c {
	case '"':
		return "#quot;"
	case '<':
		return "#lt;"
	case '>':
		return "#gt;"
	case '\'', '(', ')', '[', '{', '}', '|', '#', ';':
		return fmt.Sprintf("#%d;", c)
	default:
		return ""
	}
}

func entityFixKind(kind string) bool {
	return kind == kindFlowchart
}

func quoteEscapeOwned(kind string) bool {
	return kind == kindFlowchart || kind == kindSequence || kind == "pie" || kind == "swimlane"
}

func shapeOrArrowBackslash(src []byte, at, limit int) bool {
	if at > 0 && strings.IndexByte("[|/-", src[at-1]) >= 0 {
		return true
	}
	return src[at+1] == '|' && at+2 < limit && src[at+2] == '-'
}

func breakTagAt(src []byte, at, limit int) bool {
	for _, tag := range []string{"<br>", "<br/>", "<br />"} {
		if at+len(tag) <= limit && strings.EqualFold(string(src[at:at+len(tag)]), tag) {
			return true
		}
	}
	return false
}

func backslashEscape(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	codeBytes(b, '\\', func(at int, ln sourceLine) int {
		if at+1 >= ln.end {
			return at
		}
		c := b.Source[at+1]
		code := backslashEntity(c)
		switch {
		case c == '\\', c == '<' && breakTagAt(b.Source, at+1, ln.end):
			return at + 2
		case code == "", c == '"' && quoteEscapeOwned(b.Kind), shapeOrArrowBackslash(b.Source, at, ln.end):
			return at
		}
		d := diagnostic(row, withValue(row, charPlaceholder, string(c)), spanAt(at, at+2))
		if entityFixKind(b.Kind) && errorFromHere(b, at, ln) {
			d.Fixes = []diag.Fix{safeFix("Replace it with "+code, replaceEdit(at, at+2, code))}
		}
		out = append(out, d)
		return at + 2
	})
	return out
}

func firstOutsideQuotes(src []byte, from, limit int, want byte) int {
	quoted := false
	for i := from; i < limit; i++ {
		switch {
		case src[i] == '"':
			quoted = !quoted
		case src[i] == want && !quoted:
			return i
		}
	}
	return -1
}

func closesEntity(src []byte, from, at int) bool {
	for j := at - 1; j >= from; j-- {
		switch c := src[j]; {
		case c == '#':
			_, end, ok := mermaidEntity(src, j)
			return ok && end == at+1
		case !isWordByte(c):
			return false
		}
	}
	return false
}

func semicolonInText(b *Block, row Row) []diag.Diagnostic {
	if b.Kind != kindSequence {
		return nil
	}
	var out []diag.Diagnostic
	lines := codeLines(b)
	for _, ln := range lines[min(1, len(lines)):] {
		colon := firstOutsideQuotes(b.Source, ln.start, ln.end, ':')
		if colon < 0 {
			continue
		}
		for p := colon + 1; p < ln.end; p++ {
			if b.Source[p] != ';' || closesEntity(b.Source, colon+1, p) || !errorFromHere(b, p, ln) {
				continue
			}
			out = append(out, diagnostic(row, row.Summary, spanAt(p, p+1)))
		}
	}
	return out
}

type reservedSyntax struct {
	words     []string
	edges     string
	brackets  bool
	textAfter byte
}

var reservedWords = map[string]reservedSyntax{
	kindFlowchart: {words: []string{"end", "style", "class", "classDef", "linkStyle", "click", "subgraph", "graph", "flowchart", "call", "href", "interpolate"}, edges: "-=.<&~", brackets: true},
	"er":          {words: []string{"end"}, edges: "|}{o"},
	kindSequence:  {words: []string{"end"}, edges: "-", textAfter: ':'},
}

type nameScan struct {
	quoted bool
	depth  int
	piped  bool
}

func (s *nameScan) step(c byte, brackets bool) {
	switch {
	case c == '"':
		s.quoted = !s.quoted
	case !s.quoted && brackets:
		s.bracket(c)
	}
}

func (s *nameScan) bracket(c byte) {
	switch {
	case c == '[' || c == '(' || c == '{':
		s.depth++
	case (c == ']' || c == ')' || c == '}') && s.depth > 0:
		s.depth--
	case c == '|' && s.depth == 0:
		s.piped = !s.piped
	}
}

func (s *nameScan) inside() bool { return s.quoted || s.depth > 0 || s.piped }

func reservedWord(b *Block, row Row) []diag.Diagnostic {
	syn, ok := reservedWords[b.Kind]
	if !ok {
		return nil
	}
	var out []diag.Diagnostic
	lines := codeLines(b)
	for _, ln := range lines[min(1, len(lines)):] {
		if errorFromHere(b, ln.start, ln) {
			out = append(out, reservedOnLine(b, row, syn, ln)...)
		}
	}
	return out
}

func reservedOnLine(b *Block, row Row, syn reservedSyntax, ln sourceLine) []diag.Diagnostic {
	src := b.Source
	limit := reservedLimit(src, syn, ln)
	var out []diag.Diagnostic
	first := skipBlanks(src, ln.start, limit)
	var scan nameScan
	for i := first; i < limit; {
		if !isWordByte(src[i]) || scan.inside() {
			scan.step(src[i], syn.brackets)
			i++
			continue
		}
		end := i
		for end < limit && isWordByte(src[end]) {
			end++
		}
		word := string(src[i:end])
		if i == first && slices.Contains(syn.words, word) && !edgeFollows(src, end, limit, syn.edges) {
			return nil
		}
		if slices.Contains(syn.words, word) {
			out = append(out, diagnostic(row, withValue(row, tokenPlaceholder, word), spanAt(i, end)))
		}
		i = end
	}
	return out
}

func reservedLimit(src []byte, syn reservedSyntax, ln sourceLine) int {
	limit := ln.end
	if at := firstPairOutsideQuotes(src, ln.start, limit, commentMarker); at >= 0 {
		limit = at
	}
	if syn.textAfter == 0 {
		return limit
	}
	if at := firstOutsideQuotes(src, ln.start, limit, syn.textAfter); at >= 0 {
		return at
	}
	return limit
}

func edgeFollows(src []byte, at, limit int, edges string) bool {
	at = skipBlanks(src, at, limit)
	return at < limit && strings.IndexByte(edges, src[at]) >= 0
}

var markdownStringKinds = []string{kindFlowchart}

func markdownStringUnquoted(b *Block, row Row) []diag.Diagnostic {
	if !slices.Contains(markdownStringKinds, b.Kind) {
		return nil
	}
	var out []diag.Diagnostic
	for _, ln := range codeLines(b) {
		for i := ln.start; i+1 < ln.end; i++ {
			close, ok := backtickLabel(b.Source, i, ln.end)
			if !ok || containsOffset(b.Removed, i) {
				continue
			}
			out = append(out, diagnostic(row, row.Summary, spanAt(i+1, close+1)))
			i = close
		}
	}
	return out
}

func backtickLabel(src []byte, at, limit int) (int, bool) {
	c := src[at]
	if c != '[' && c != '(' && c != '{' || src[at+1] != '`' {
		return 0, false
	}
	close := at + 2
	for close < limit && src[close] != '`' {
		close++
	}
	return close, close+1 < limit && isLabelCloser(src[close+1])
}
