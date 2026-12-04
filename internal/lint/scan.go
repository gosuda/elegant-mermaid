package lint

import (
	"github.com/gosuda/elegant-mermaid/internal/diag"
	"github.com/gosuda/elegant-mermaid/internal/source"
	"github.com/gosuda/elegant-mermaid/internal/syntax"
)

type sourceLine struct {
	start int
	end   int
}

func codeLines(b *Block) []sourceLine {
	var out []sourceLine
	for pos := 0; pos < len(b.Source); {
		ln := lineAt(b.Source, pos)
		pos = ln.next
		first := skipBlanks(b.Source, ln.start, ln.end)
		if first == ln.end || containsOffset(b.Removed, first) {
			continue
		}
		out = append(out, sourceLine{start: ln.start, end: ln.end})
	}
	return out
}

func errorStartIn(b *Block, from, to int) (int, bool) {
	for _, d := range b.Syntax {
		if d.Severity == diag.SeverityError && d.Span.Start >= from && d.Span.Start < to {
			return d.Span.Start, true
		}
	}
	return 0, false
}

func isWordByte(c byte) bool {
	return c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9' || c == '_'
}

func mermaidEntity(src []byte, at int) (string, int, bool) {
	if at >= len(src) || src[at] != '#' {
		return "", 0, false
	}
	end := at + 1
	for end < len(src) && isWordByte(src[end]) {
		end++
	}
	if end == at+1 || end >= len(src) || src[end] != ';' {
		return "", 0, false
	}
	return string(src[at+1 : end]), end + 1, true
}

func entityDecodes(name string) bool {
	code := "#" + name + ";"
	return syntax.DecodeEntities(code) != code
}

func htmlEntity(src []byte, at int) (string, int, bool) {
	if at >= len(src) || src[at] != '&' {
		return "", 0, false
	}
	start, digits := htmlEntityBody(src, at+1)
	end := start
	for end < len(src) && digits(src[end]) {
		end++
	}
	if end == start || end >= len(src) || src[end] != ';' {
		return "", 0, false
	}
	return string(src[at+1 : end]), end + 1, true
}

func htmlEntityBody(src []byte, start int) (int, func(byte) bool) {
	if start >= len(src) || src[start] != '#' {
		return start, isAlnumByte
	}
	start++
	if start < len(src) && (src[start] == 'x' || src[start] == 'X') {
		return start + 1, isHexDigit
	}
	return start, isDecimalDigit
}

func isDecimalDigit(c byte) bool { return c >= '0' && c <= '9' }

func isHexDigit(c byte) bool {
	return isDecimalDigit(c) || c >= 'a' && c <= 'f' || c >= 'A' && c <= 'F'
}

func isAlnumByte(c byte) bool {
	return isDecimalDigit(c) || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z'
}

type lookalike struct {
	name  string
	ascii string
}

var lookalikes = map[rune]lookalike{
	'\u2010': {"hyphen", "-"},
	'\u2011': {"non-breaking hyphen", "-"},
	'\u2012': {"figure dash", "-"},
	'\u2013': {"en dash", "--"},
	'\u2014': {"em dash", "--"},
	'\u2015': {"horizontal bar", "--"},
	'\u2212': {"minus sign", "-"},
	'\uFE58': {"small em dash", "--"},
	'\uFE63': {"small hyphen-minus", "-"},
	'\uFF0D': {"fullwidth hyphen-minus", "-"},
	'\u2192': {"rightwards arrow", "-->"},
	'\u27F6': {"long rightwards arrow", "-->"},
	'\u2794': {"heavy wide-headed rightwards arrow", "-->"},
	'\u279C': {"heavy round-tipped rightwards arrow", "-->"},
	'\u21D2': {"rightwards double arrow", "==>"},
	'\u27F9': {"long rightwards double arrow", "==>"},
	'\u2190': {"leftwards arrow", ""},
	'\u2194': {"left right arrow", "<-->"},
	'\u201C': {"left double quotation mark", "\""},
	'\u201D': {"right double quotation mark", "\""},
	'\u201E': {"double low-9 quotation mark", "\""},
	'\u201F': {"double high-reversed-9 quotation mark", "\""},
	'\u2033': {"double prime", "\""},
	'\uFF02': {"fullwidth quotation mark", "\""},
	'\u2018': {"left single quotation mark", "'"},
	'\u2019': {"right single quotation mark", "'"},
	'\u201A': {"single low-9 quotation mark", "'"},
	'\u201B': {"single high-reversed-9 quotation mark", "'"},
	'\u2032': {"prime", "'"},
	'\uFF07': {"fullwidth apostrophe", "'"},
	'\uFF1A': {"fullwidth colon", ":"},
	'\u2236': {"ratio", ":"},
	'\uFF1B': {"fullwidth semicolon", ";"},
	'\uFF0C': {"fullwidth comma", ","},
	'\uFF08': {"fullwidth left parenthesis", "("},
	'\uFF09': {"fullwidth right parenthesis", ")"},
	'\uFF3B': {"fullwidth left square bracket", "["},
	'\uFF3D': {"fullwidth right square bracket", "]"},
	'\uFF5B': {"fullwidth left curly bracket", "{"},
	'\uFF5D': {"fullwidth right curly bracket", "}"},
	'\uFF1C': {"fullwidth less-than sign", "<"},
	'\uFF1E': {"fullwidth greater-than sign", ">"},
	'\uFF5C': {"fullwidth vertical line", "|"},
	'\uFF1D': {"fullwidth equals sign", "="},
	'\uFF03': {"fullwidth number sign", "#"},
	'\uFF05': {"fullwidth percent sign", "%"},
}

var invisibles = map[rune]string{
	'\u200B': "zero width space",
	'\u2060': "word joiner",
	'\uFEFF': "zero width no-break space",
	'\u180E': "Mongolian vowel separator",
	'\u2061': "function application",
	'\u2062': "invisible times",
	'\u2063': "invisible separator",
	'\u2064': "invisible plus",
}

var nonstandardSpaces = map[rune]string{
	'\u00A0': "no-break space",
	'\u1680': "Ogham space mark",
	'\u2000': "en quad",
	'\u2001': "em quad",
	'\u2002': "en space",
	'\u2003': "em space",
	'\u2004': "three-per-em space",
	'\u2005': "four-per-em space",
	'\u2006': "six-per-em space",
	'\u2007': "figure space",
	'\u2008': "punctuation space",
	'\u2009': "thin space",
	'\u200A': "hair space",
	'\u202F': "narrow no-break space",
	'\u205F': "medium mathematical space",
	'\u3000': "ideographic space",
}

func safeFix(title string, edits ...diag.Edit) diag.Fix {
	return diag.Fix{Title: title, Safety: diag.FixSafe, Edits: edits}
}

func replaceEdit(start, end int, text string) diag.Edit {
	return diag.Edit{Span: source.Span{Start: start, End: end}, NewText: text}
}
