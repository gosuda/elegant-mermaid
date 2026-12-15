package tui

import (
	"strings"
	"unicode/utf8"

	"github.com/gosuda/elegant-mermaid/internal/termgfx"
)

func stripSGR(text string) string {
	var out strings.Builder
	for len(text) > 0 {
		if n := sgrLength(text); n > 0 {
			text = text[n:]
			continue
		}
		r, n := utf8.DecodeRuneInString(text)
		out.WriteRune(r)
		text = text[n:]
	}
	return out.String()
}

func sgrLength(text string) int {
	if !strings.HasPrefix(text, "\x1b[") {
		return 0
	}
	for i := 2; i < len(text); i++ {
		if text[i] == 'm' {
			return i + 1
		}
		if text[i] != ';' && (text[i] < '0' || text[i] > '9') {
			break
		}
	}
	return 0
}

func coloredSlice(text string, offset, width int) string {
	const fg = "\x1b[39m"
	source, current := fg, fg
	var out strings.Builder
	out.Grow(width)
	for len(text) > 0 && width > 0 {
		if n := sgrLength(text); n > 0 {
			source = text[:n]
			text = text[n:]
			continue
		}
		r, n := utf8.DecodeRuneInString(text)
		text = text[n:]
		if offset > 0 {
			offset--
			continue
		}
		writeColoredRune(&out, r, source, &current)
		width--
	}
	for range width {
		out.WriteByte(' ')
	}
	if current != fg {
		out.WriteString(fg)
	}
	return out.String()
}

func writeColoredRune(out *strings.Builder, r rune, source string, current *string) {
	if r != ' ' && source != *current {
		out.WriteString(source)
		*current = source
	}
	if r < 32 || r == 127 {
		r = '�'
	}
	out.WriteRune(r)
}

func terminalText(s State) string {
	rows := strings.Split(strings.TrimSuffix(Frame(s), "\n"), "\n")
	if s.Color == 0 || s.Mode != termgfx.ModeCells || s.Panel != "" || s.Empty || s.MissingBlocks || s.FrameRev == 0 {
		return strings.Join(rows, "\r\n")
	}
	for r := range s.Height - 2 {
		index := s.OffsetY + r
		if index < len(s.ColoredText) {
			rows[r] = coloredSlice(s.ColoredText[index], s.OffsetX, s.Width)
		}
	}
	return strings.Join(rows, "\r\n")
}
