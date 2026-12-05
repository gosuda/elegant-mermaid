package syntax

import (
	"strconv"
	"strings"
	"unicode/utf8"

	"github.com/gosuda/elegant-mermaid/internal/gen"
)

// LiteralMark is written by DecodeEntities before each character that the styled-label
// reader could read as syntax although it came from decoding: a decoded syntax
// character, and the `<` of a break tag that holds a decoded character. The reader shows
// the character after it as text and drops the mark.
const LiteralMark = '\uFDD0'

const literalMark = string(LiteralMark)

// DecodeEntities applies the label entity rule of spec/preprocessing.md: a Mermaid
// entity code `#name;` or `#digits;` and an HTML character reference `&name;`,
// `&#digits;`, or `&#xhex;` become their characters in one left-to-right pass, a
// decoded character is never read again, and LiteralMark keeps a decoded character from
// acting as label syntax.
func DecodeEntities(text string) string {
	if !strings.ContainsAny(text, "#&"+literalMark) {
		return text
	}
	var out strings.Builder
	out.Grow(len(text))
	var decoded []decodedSpan
	for i := 0; i < len(text); {
		value, size := referenceAt(text[i:])
		switch {
		case size > 0:
			start := out.Len()
			for _, r := range value {
				if marksSyntax(r) {
					out.WriteString(literalMark)
				}
				out.WriteRune(r)
			}
			decoded = append(decoded, decodedSpan{start, out.Len()})
			i += size
		case strings.HasPrefix(text[i:], literalMark):
			out.WriteString(literalMark + literalMark)
			i += len(literalMark)
		default:
			out.WriteByte(text[i])
			i++
		}
	}
	return markBreakTags(out.String(), decoded)
}

type decodedSpan struct{ start, end int }

func marksSyntax(r rune) bool {
	return r == '*' || r == '_' || r == '$' || r == '\\' || r == LiteralMark
}

// markBreakTags marks the `<` of each break tag that overlaps a decoded span. Upstream
// parses tags before it decodes, so an entity form never completes a break tag there.
func markBreakTags(text string, decoded []decodedSpan) string {
	var out strings.Builder
	last, next, marked := 0, 0, false
	for at := 0; next < len(decoded); at++ {
		offset := strings.IndexByte(text[at:], '<')
		if offset < 0 {
			break
		}
		at += offset
		size := breakTagSize(text[at:])
		if size == 0 {
			continue
		}
		for next < len(decoded) && decoded[next].end <= at {
			next++
		}
		if next < len(decoded) && decoded[next].start < at+size {
			out.WriteString(text[last:at])
			out.WriteString(literalMark)
			last, marked = at, true
		}
	}
	if !marked {
		return text
	}
	out.WriteString(text[last:])
	return out.String()
}

func breakTagSize(text string) int {
	for _, tag := range []string{"<br>", "<br/>", "<br />"} {
		if len(text) >= len(tag) && strings.EqualFold(text[:len(tag)], tag) {
			return len(tag)
		}
	}
	return 0
}

// PlainText drops each LiteralMark and keeps the character after it, for text that
// is shown without the styled-label reader.
func PlainText(text string) string {
	if !strings.Contains(text, literalMark) {
		return text
	}
	var out strings.Builder
	out.Grow(len(text))
	for rest := text; rest != ""; {
		before, after, found := strings.Cut(rest, literalMark)
		out.WriteString(before)
		if !found {
			break
		}
		_, size := utf8.DecodeRuneInString(after)
		out.WriteString(after[:size])
		rest = after[size:]
	}
	return out.String()
}

func referenceAt(text string) (string, int) {
	switch {
	case text[0] == '#':
		return mermaidCode(text)
	case strings.HasPrefix(text, "&#"):
		return numericReference(text)
	case text[0] == '&':
		return namedReference(text)
	}
	return "", 0
}

func mermaidCode(text string) (string, int) {
	name, size := terminated(text, 1, isEntityWordByte)
	if size == 0 {
		return "", 0
	}
	if digitsOnly(name) {
		return scalar(name, 10, size)
	}
	return named(name, size)
}

func numericReference(text string) (string, int) {
	base, start, accept := 10, 2, isDigitByte
	if len(text) > 2 && (text[2] == 'x' || text[2] == 'X') {
		base, start, accept = 16, 3, isHexByte
	}
	digits, size := terminated(text, start, accept)
	if size == 0 {
		return "", 0
	}
	return scalar(digits, base, size)
}

func namedReference(text string) (string, int) {
	name, size := terminated(text, 1, isAlnumByte)
	if size == 0 {
		return "", 0
	}
	return named(name, size)
}

func terminated(text string, start int, accept func(byte) bool) (string, int) {
	end := start
	for end < len(text) && accept(text[end]) {
		end++
	}
	if end == start || end >= len(text) || text[end] != ';' {
		return "", 0
	}
	return text[start:end], end + 1
}

func scalar(digits string, base, size int) (string, int) {
	code, err := strconv.ParseUint(digits, base, 32)
	if err != nil {
		return "", 0
	}
	r := rune(code)
	if r == 0 || !utf8.ValidRune(r) {
		return "", 0
	}
	return string(r), size
}

func named(name string, size int) (string, int) {
	row, found := entityRow("&" + name + ";")
	if !found {
		return "", 0
	}
	var out strings.Builder
	for _, cp := range row.CPS {
		out.WriteRune(rune(cp))
	}
	return out.String(), size
}

func isEntityWordByte(b byte) bool { return isAlnumByte(b) || b == '_' }

func isAlnumByte(b byte) bool {
	return isDigitByte(b) || b >= 'a' && b <= 'z' || b >= 'A' && b <= 'Z'
}

func isDigitByte(b byte) bool { return b >= '0' && b <= '9' }

func isHexByte(b byte) bool {
	return isDigitByte(b) || b >= 'a' && b <= 'f' || b >= 'A' && b <= 'F'
}

func digitsOnly(s string) bool {
	for i := range len(s) {
		if !isDigitByte(s[i]) {
			return false
		}
	}
	return true
}

func entityRow(key string) (gen.Entity, bool) {
	lo, hi := 0, len(gen.Entities)
	for lo < hi {
		mid := int(uint(lo+hi) >> 1)
		switch strings.Compare(gen.Entities[mid].Name, key) {
		case 0:
			return gen.Entities[mid], true
		case -1:
			lo = mid + 1
		default:
			hi = mid
		}
	}
	return gen.Entity{}, false
}
