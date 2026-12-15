package tui

import "testing"

func TestColoredSliceChangesForegroundOnlyAtVisibleGlyphs(t *testing.T) {
	const stroke = "\x1b[38;5;42m"
	const fg = "\x1b[39m"
	for _, row := range []struct{ source, want string }{
		{stroke + "─  ────" + fg, "  " + stroke + "───" + fg},
		{stroke + "─  ─" + fg, "  " + stroke + "─  " + fg},
		{stroke + "─     ─" + fg, "     "},
		{stroke + "─  " + fg + "abc", "  abc"},
		{stroke + "── " + stroke + "─ " + fg + "A", stroke + "─ ─ " + fg + "A"},
		{"xA\tB\x7f", "A�B� "},
		{"", "     "},
	} {
		if got := coloredSlice(row.source, 1, 5); got != row.want {
			t.Errorf("columns [1,6) of %q: got %q, want %q", row.source, got, row.want)
		}
	}
}
