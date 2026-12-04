package syntax

import (
	"strconv"
	"strings"
	"unicode/utf8"

	"github.com/gosuda/elegant-mermaid/internal/gen"
)

// DecodeEntities applies the label entity rule of spec/preprocessing.md: a Mermaid
// entity code `#name;` or `#digits;` and an HTML character reference `&name;`,
// `&#digits;`, or `&#xhex;` become their characters in one left-to-right pass, and a
// decoded character is never read again.
func DecodeEntities(text string) string {
	if strings.IndexAny(text, "#&") < 0 {
		return text
	}
	var out strings.Builder
	out.Grow(len(text))
	for i := 0; i < len(text); {
		c := text[i]
		if c != '#' && c != '&' {
			out.WriteByte(c)
			i++
			continue
		}
		decoded, size := referenceAt(text[i:])
		if size == 0 {
			out.WriteByte(c)
			i++
			continue
		}
		out.WriteString(decoded)
		i += size
	}
	return out.String()
}

func referenceAt(text string) (string, int) {
	if text[0] == '#' {
		return mermaidCode(text)
	}
	if strings.HasPrefix(text, "&#") {
		return numericReference(text)
	}
	return namedReference(text)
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
