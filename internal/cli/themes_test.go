package cli

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"os"
	"slices"
	"strings"
	"testing"
)

type specTheme struct {
	Name   string            `json:"name"`
	Tokens map[string]string `json:"tokens"`
}

const themeDemo = "flowchart LR\n  A --> B\n"

func specThemes(t *testing.T) []specTheme {
	t.Helper()
	data, err := os.ReadFile("../../spec/data/themes.json")
	if err != nil {
		t.Fatal(err)
	}
	var rows []specTheme
	if err := json.Unmarshal(data, &rows); err != nil {
		t.Fatal(err)
	}
	if len(rows) != 23 {
		t.Fatalf("spec/data/themes.json holds %d themes, want 23", len(rows))
	}
	return rows
}

func specThemeList(t *testing.T) string {
	t.Helper()
	var names []string
	for _, row := range specThemes(t) {
		names = append(names, row.Name)
	}
	slices.Sort(names)
	return strings.Join(names, ", ")
}

func truecolourEscape(t *testing.T, hex string) string {
	t.Helper()
	var r, g, b int
	if _, err := fmt.Sscanf(hex, "#%02x%02x%02x", &r, &g, &b); err != nil {
		t.Fatalf("%q: %v", hex, err)
	}
	return fmt.Sprintf("\x1b[38;2;%d;%d;%dm", r, g, b)
}

func renderTruecolourText(t *testing.T, name string) string {
	t.Helper()
	var out, errout bytes.Buffer
	err := Run(context.Background(), Config{
		Args:     []string{"render", "-e", "text", "--color", "always", "-t", name},
		Stdin:    strings.NewReader(themeDemo),
		Stdout:   &out,
		Stderr:   &errout,
		Terminal: TerminalEnv{ColorTerm: "truecolor", Term: "xterm-256color"},
	})
	if err != nil || errout.Len() != 0 {
		t.Fatalf("%s: %v %q", name, err, errout.String())
	}
	return out.String()
}

func TestRenderAcceptsEverySpecTheme(t *testing.T) {
	for _, row := range specThemes(t) {
		svg, stderr, code := invoke(t, themeDemo, "render", "-e", "svg", "-t", row.Name)
		if bg := ".emd-bg{fill:" + row.Tokens["bg"] + "}"; code != 0 || stderr != "" || !strings.Contains(svg, bg) {
			t.Fatalf("%s svg: exit %d stderr %q, want %s in output", row.Name, code, stderr, bg)
		}
		text := renderTruecolourText(t, row.Name)
		if border := truecolourEscape(t, row.Tokens["border"]); !strings.Contains(text, border) {
			t.Fatalf("%s text: no %q border escape in %q", row.Name, border, text)
		}
	}
}

func TestRenderRejectsUnknownTheme(t *testing.T) {
	want := "invalid value nope for -t; expected one of: " + specThemeList(t) + "\n"
	for _, format := range []string{"svg", "text"} {
		out, stderr, code := invoke(t, themeDemo, "render", "-e", format, "-t", "nope")
		if code != 2 || out != "" || stderr != want {
			t.Fatalf("-e %s: exit %d stdout %q stderr %q, want exit 2 and %q", format, code, out, stderr, want)
		}
	}
}

func TestRenderHelpListsEverySpecTheme(t *testing.T) {
	out, stderr, code := invoke(t, "", "render", "--help")
	want := "Themes: " + specThemeList(t) + ". PNG needs"
	if code != 0 || stderr != "" || !strings.Contains(out, want) {
		t.Fatalf("exit %d stderr %q, want %q in %q", code, stderr, want, out)
	}
}

func TestRenderThemePrecedenceAndBaseVariables(t *testing.T) {
	darkDoc := "---\nconfig:\n  theme: dark\n---\nflowchart LR\n  A --> B\n"
	requireRenderContains(t, darkDoc, ".emd-bg{fill:#333333}", "render", "-e", "svg")
	requireRenderContains(t, darkDoc, ".emd-bg{fill:#fcfcfd}", "render", "-e", "svg", "-t", "elegant-light")
	requireMalformedTheme(t)
	requireBaseVariableColours(t)
}

func requireRenderContains(t *testing.T, src, want string, args ...string) {
	t.Helper()
	svg, stderr, code := invoke(t, src, args...)
	if code != 0 || stderr != "" || !strings.Contains(svg, want) {
		t.Fatalf("render failed: code=%d stderr=%q want %q svg=%q", code, stderr, want, svg)
	}
}

func requireMalformedTheme(t *testing.T) {
	t.Helper()
	badDoc := "---\nconfig:\n  theme: misspelled-theme\n---\nflowchart LR\n  A --> B\n"
	_, stderr, code := invoke(t, badDoc, "render", "-e", "svg")
	if code != 1 || !strings.Contains(stderr, "config/malformed") {
		t.Fatalf("misspelled frontmatter theme should exit 1 with config/malformed: code=%d stderr=%q", code, stderr)
	}
}

func requireBaseVariableColours(t *testing.T) {
	t.Helper()
	baseVarsDoc := "%%{init: {'theme': 'base', 'themeVariables': {'lineColor': '#cc3311', 'primaryColor': '#ffeecc'}}}%%\nflowchart LR\n  A --> B\n"
	varSvg, stderr, code := invoke(t, baseVarsDoc, "render", "-e", "svg")
	if code != 0 || stderr != "" || !strings.Contains(varSvg, ".emd-s-edge{fill:none;stroke:#cc3311") || !strings.Contains(varSvg, ".emd-s-mark{fill:#cc3311;stroke:#cc3311") {
		t.Fatalf("base lineColor override did not colour stroke and arrowhead: code=%d stderr=%q svg=%q", code, stderr, varSvg)
	}

	darkVarsDoc := "%%{init: {'theme': 'base', 'themeVariables': {'primaryColor': '#411d4e', 'darkMode': true}}}%%\nflowchart LR\n  A --> B\n"
	requireRenderContains(t, darkVarsDoc, ".emd-s-node{fill:#411d4e;stroke:#524b54", "render", "-e", "svg")
}
