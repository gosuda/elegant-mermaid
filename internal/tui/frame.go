package tui

import (
	"fmt"
	"strings"
	"unicode"

	"github.com/gosuda/elegant-mermaid/internal/termgfx"
)

const (
	keyRow       = "? help  q quit  d diagnostics  arrows/hjkl pan  0 fit"
	emptyMessage = "Empty diagram: add a Mermaid header such as flowchart TD; waiting for changes"
)

func pad(text string, width int) string {
	clean := strings.Map(func(r rune) rune {
		if unicode.IsControl(r) {
			return '\uFFFD'
		}
		return r
	}, text)
	runes := []rune(clean)
	runes = runes[:min(len(runes), width)]
	return string(runes) + strings.Repeat(" ", width-len(runes))
}

func sliceRunes(text string, skip int) string {
	runes := []rune(text)
	return string(runes[min(max(0, skip), len(runes)):])
}

func Frame(s State) string {
	rows := viewport(s)
	rows = append(rows, status(s), keyRow)
	for i := range rows {
		rows[i] = pad(rows[i], s.Width)
	}
	return strings.Join(rows, "\n") + "\n"
}

func viewport(s State) []string {
	if s.Panel != "" {
		return panel(s)
	}
	if s.MissingBlocks {
		return wrapMessage("no Mermaid blocks found in "+s.Path+"; add a fenced code block labelled mermaid", s.Width, s.Height-2)
	}
	if s.Empty {
		return wrapMessage(emptyMessage, s.Width, s.Height-2)
	}
	rows := make([]string, s.Height-2)
	if s.Mode != termgfx.ModeCells || s.FrameRev == 0 {
		return rows
	}
	for r := range rows {
		index := s.OffsetY + r
		if index >= len(s.Text) {
			continue
		}
		line := []rune(s.Text[index])
		rows[r] = string(line[min(s.OffsetX, len(line)):])
	}
	return rows
}

func wrapLines(text string, width int) []string {
	if width <= 0 {
		return nil
	}
	var lines []string
	current := ""
	for word := range strings.FieldsSeq(text) {
		if current != "" && len([]rune(current))+1+len([]rune(word)) <= width {
			current += " " + word
			continue
		}
		if current != "" {
			lines = append(lines, current)
			current = ""
		}
		runes := []rune(word)
		for len(runes) > width {
			lines = append(lines, string(runes[:width]))
			runes = runes[width:]
		}
		current = string(runes)
	}
	if current != "" {
		lines = append(lines, current)
	}
	return lines
}

func wrapMessage(text string, width, height int) []string {
	rows := make([]string, height)
	for i, line := range wrapLines(text, width) {
		if i >= height {
			break
		}
		rows[i] = line
	}
	return rows
}

func panel(s State) []string {
	title, content := panelContent(s)
	rows := make([]string, s.Height-2)
	rows[0] = "+- " + title + " " + strings.Repeat("-", max(0, s.Width-len(title)-5)) + "+"
	slots := len(rows) - 2
	inner := max(0, s.Width-4)
	body := panelBody(s, content, slots, inner)
	for i := range slots {
		text := ""
		if i < len(body) {
			text = body[i]
		}
		rows[i+1] = "| " + pad(text, inner) + " |"
	}
	rows[len(rows)-1] = "+" + strings.Repeat("-", max(0, s.Width-2)) + "+"
	return rows
}

func panelBody(s State, content []string, slots, inner int) []string {
	if slots <= 0 || len(content) == 0 {
		return nil
	}
	index, scroll := s.DiagIndex, s.DiagScroll
	if s.Panel == "keys" {
		index, scroll = s.KeysIndex, s.KeysScroll
	}
	sel := max(0, min(index, len(content)-1))
	maxScroll := max(0, len([]rune(content[sel]))-inner)
	scroll = max(0, min(scroll, maxScroll))
	if slots == 1 {
		return []string{sliceRunes(content[sel], scroll)}
	}
	var out []string
	if len(content) <= slots {
		for i, line := range content {
			if i == sel {
				line = sliceRunes(line, scroll)
			}
			out = append(out, line)
		}
	} else {
		listSlots := slots - 1
		start := max(0, min(sel-(listSlots-1), len(content)-listSlots))
		for i := start; i < start+listSlots; i++ {
			line := content[i]
			if i == sel {
				line = sliceRunes(line, scroll)
			}
			out = append(out, line)
		}
		out = append(out, fmt.Sprintf("... %d more", len(content)-listSlots))
	}
	if s.Panel == "diagnostics" && len([]rune(content[sel])) > inner && len(out)+2 <= slots {
		out = append(out, "")
		for _, detail := range wrapLines(content[sel], inner) {
			if len(out) >= slots {
				break
			}
			out = append(out, detail)
		}
	}
	return out
}

func keysLines() []string {
	return []string{
		"arrows, hjkl    pan", "+ -             zoom (pixel modes)", "0               fit / origin",
		"n, p            next, previous block", "t               cycle theme", "c               toggle charset",
		"g               cycle graphics mode", "d               diagnostics panel", "r               reload INPUT",
		"?               this key reference", "Esc             close panel", "q, Ctrl-C       quit",
	}
}

func panelContent(s State) (string, []string) {
	if s.Panel == "keys" {
		return "Keys", keysLines()
	}
	if len(s.Diagnostics) == 0 {
		return "Diagnostics", []string{"No diagnostics"}
	}
	return "Diagnostics", s.Diagnostics
}

func status(s State) string {
	parts := statusMessages(s)
	kind := s.Kind
	if s.Displayed == 0 || s.Empty || s.MissingBlocks || kind == "" {
		kind = "-"
	}
	if s.Blocks > 0 && !s.MissingBlocks && !s.Empty && s.Displayed != 0 {
		kind += fmt.Sprintf(" %d/%d", s.Block, s.Blocks)
	}
	zoom := "-"
	if s.Mode.Pixel() {
		zoom = fmt.Sprintf("%d%%", s.Zoom)
		if s.Fit {
			zoom = "fit"
		}
	}
	revision := "-"
	if s.Displayed != 0 {
		revision = fmt.Sprint(s.Displayed)
	}
	parts = append(parts, kind, s.Mode.String(), zoom, fmt.Sprintf("E %d errors W %d warnings", s.Errors, s.Warnings), "REV "+revision)
	tail := " | " + strings.Join(parts, " | ")
	path := s.Path
	if len([]rune(path+tail)) > s.Width {
		path = shortPath(path, s.Width-len([]rune(tail))-3)
	}
	return path + tail
}

func shortPath(path string, keep int) string {
	if keep < 1 {
		return "..."
	}
	runes := []rune(path)
	return "..." + string(runes[max(0, len(runes)-keep):])
}

func statusMessages(s State) []string {
	var parts []string
	if s.WatchLost {
		parts = append(parts, "WATCH LOST: recreate "+s.Path+"; retrying")
	}
	if s.Displayed != 0 && s.Errors > 0 {
		parts = append(parts, staleMessage(s))
	}
	w, h, vw, vh := s.Extent()
	if w <= vw && h <= vh {
		return parts
	}
	if s.Mode.Pixel() {
		w = (w + s.CellW - 1) / s.CellW
		h = (h + s.CellH - 1) / s.CellH
	}
	return append(parts, fmt.Sprintf("%dx%d cells; pan available", w, h))
}

func staleMessage(s State) string {
	if s.FrameRev == 0 {
		return "No valid revision yet; fix the source or press r"
	}
	return fmt.Sprintf("STALE revision %d; latest revision %d has errors", s.FrameRev, s.Displayed)
}
