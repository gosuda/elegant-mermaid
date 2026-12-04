package cli

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const labelGoldenDir = "../../spec/golden/labels"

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
