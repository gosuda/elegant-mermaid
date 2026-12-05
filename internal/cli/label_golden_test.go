package cli

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const labelGoldenDir = "../../spec/golden/labels"

var labelOutputFormats = [][]string{
	{"-e", "svg"},
	{"-e", "svg", "--svg-text", "paths"},
	{"-e", "text", "--charset", "unicode"},
	{"-e", "text", "--charset", "ascii"},
}

// TestLabelMarksStayOutOfOutput renders every label case, whose source shows no U+FDD0,
// standalone in each text-bearing format and as one Markdown host, so a U+FDD0 in any
// output is a literal mark that skipped the styled-label reader. A PNG holds no text
// chunk; it draws the scene text that the SVG output writes.
func TestLabelMarksStayOutOfOutput(t *testing.T) {
	sources := labelGoldenSources(t)
	var host strings.Builder
	for _, path := range sources {
		source := readText(t, path)
		requireShowsNoMark(t, path, source)
		for _, format := range labelOutputFormats {
			out, stderr, code := invoke(t, source, append([]string{"render", "--color", "never"}, format...)...)
			if code != 0 || stderr != "" {
				t.Fatalf("%s %v: exit=%d stderr=%q", path, format, code, stderr)
			}
			requireNoMark(t, filepath.Base(path)+" "+strings.Join(format, " "), out)
		}
		host.WriteString("```mermaid\n" + source + "```\n")
	}
	t.Chdir(writeLintFiles(t, map[string]string{"labels.md": host.String()}))
	requireMarkdownSuccess(t, "render", "labels.md", "-o", "out.md", "-a", "assets", "--color", "never")
	outputs, err := filepath.Glob(filepath.Join("assets", "out-*.svg"))
	if err != nil {
		t.Fatal(err)
	}
	if len(outputs) != len(sources) {
		t.Fatalf("Markdown host wrote %d images for %d blocks", len(outputs), len(sources))
	}
	for _, path := range append(outputs, "out.md") {
		requireNoMark(t, path, readText(t, path))
	}
}

func requireShowsNoMark(t *testing.T, path, source string) {
	t.Helper()
	if strings.ContainsRune(source, '\ufdd0') || strings.Contains(strings.ToLower(source), "fdd0") || strings.Contains(source, "64976") {
		t.Fatalf("%s shows U+FDD0, so its output may hold one", path)
	}
}

func requireNoMark(t *testing.T, where, output string) {
	t.Helper()
	if at := strings.IndexRune(output, '\ufdd0'); at >= 0 {
		t.Errorf("%s: literal mark at byte %d in %q", where, at, output[max(0, at-40):min(len(output), at+40)])
	}
}

func TestLabelEscapeGolden(t *testing.T) {
	sources := labelGoldenSources(t)
	update := os.Getenv("EMD_UPDATE_LABEL_CASES") == "1"
	for _, path := range sources {
		t.Run(filepath.Base(path), func(t *testing.T) {
			checkLabelGolden(t, path, update)
		})
	}
}

func labelGoldenSources(t *testing.T) []string {
	t.Helper()
	sources, err := filepath.Glob(filepath.Join(labelGoldenDir, "*.mmd"))
	if err != nil {
		t.Fatal(err)
	}
	if len(sources) == 0 {
		t.Fatalf("no label golden cases in %s", labelGoldenDir)
	}
	return sources
}

func checkLabelGolden(t *testing.T, path string, update bool) {
	t.Helper()
	out := renderLabelGolden(t, path)
	golden := strings.TrimSuffix(path, ".mmd") + ".txt"
	if update {
		if err := os.WriteFile(golden, out, 0o644); err != nil {
			t.Fatal(err)
		}
		return
	}
	want, err := os.ReadFile(golden)
	if err != nil {
		t.Fatalf("%v; run EMD_UPDATE_LABEL_CASES=1 go test -run TestLabelEscapeGolden ./internal/cli", err)
	}
	if !bytes.Equal(out, want) {
		t.Fatalf("render differs from %s\ngot:\n%s\nwant:\n%s", golden, out, want)
	}
}

func renderLabelGolden(t *testing.T, path string) []byte {
	t.Helper()
	var out, stderr bytes.Buffer
	args := []string{"render", "-e", "text", "--charset", "unicode", "--color", "never", path}
	if err := Run(t.Context(), Config{Args: args, Stdout: &out, Stderr: &stderr}); err != nil {
		t.Fatalf("render failed: %v; stderr: %s", err, stderr.String())
	}
	return out.Bytes()
}
