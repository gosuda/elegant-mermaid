package cli

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestCheckAndLintRejectRepeatedStdinBeforeFixing(t *testing.T) {
	dir := t.TempDir()
	writable := filepath.Join(dir, "fixable.mmd")
	const original = "flowchart LR\n  A -> B\n"
	if err := os.WriteFile(writable, []byte(original), 0o600); err != nil {
		t.Fatal(err)
	}
	for _, args := range [][]string{
		{"check", "-", "-"},
		{"lint", "-", "-"},
		{"lint", "--fix", "-", writable, "-"},
	} {
		out, stderr, code := invoke(t, original, args...)
		if code != 2 || out != "" || stderr != "stdin (-) may be given at most once\n" {
			t.Fatalf("%v: exit=%d stdout=%q stderr=%q", args, code, out, stderr)
		}
	}
	got, err := os.ReadFile(writable)
	if err != nil {
		t.Fatal(err)
	}
	if string(got) != original {
		t.Fatalf("writable file modified on rejected command: %q", string(got))
	}

	out, stderr, code := invoke(t, original, "lint", "--fix", "-")
	if code != 0 || stderr != "" || !strings.Contains(out, "A --> B") {
		t.Fatalf("single stdin fix failed: exit=%d stdout=%q stderr=%q", code, out, stderr)
	}
}

func TestCollectDeduplicatesOverlappingRootsAndPreservesDistinctFiles(t *testing.T) {
	dir := t.TempDir()
	nested := filepath.Join(dir, "docs")
	if err := os.MkdirAll(nested, 0o700); err != nil {
		t.Fatal(err)
	}
	first := filepath.Join(nested, "a.mmd")
	twin := filepath.Join(nested, "copy.mmd")
	const body = "flowchart LR\n  A --> B\n"
	for _, p := range []string{first, twin} {
		if err := os.WriteFile(p, []byte(body), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	out, stderr, code := invoke(t, "", "check", "--output-format", "json", dir, nested, first, first)
	if code != 0 || stderr != "" {
		t.Fatalf("exit=%d stdout=%q stderr=%q", code, out, stderr)
	}
	if strings.Count(out, `"a.mmd"`) == 0 && strings.Count(out, first) != 1 {
		t.Fatalf("expected first file once: %s", out)
	}
	if !strings.Contains(out, `"summary":{"files":2,`) {
		t.Fatalf("expected 2 distinct files after deduplication: %s", out)
	}
}

func TestBareExtensionFilenamesAndHiddenDirectoryExclusions(t *testing.T) {
	dir := t.TempDir()
	hiddenDir := filepath.Join(dir, ".hidden")
	if err := os.MkdirAll(hiddenDir, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(hiddenDir, "ignored.mmd"), []byte("flowchart LR\n  A[broken\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	bareMmd := filepath.Join(dir, ".mmd")
	bareMermaid := filepath.Join(dir, ".mermaid")
	bareMd := filepath.Join(dir, ".md")
	normal := filepath.Join(dir, "normal.mmd")
	for _, p := range []string{bareMmd, bareMermaid, normal} {
		if err := os.WriteFile(p, []byte("flowchart LR\n  A --> B\n"), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.WriteFile(bareMd, []byte("# Title\n\n```mermaid\nflowchart LR\n  A --> B\n```\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	out, stderr, code := invoke(t, "", "check", "--output-format", "json", dir)
	if code != 0 || stderr != "" || !strings.Contains(out, `"summary":{"files":4,`) {
		t.Fatalf("dir scan: exit=%d stdout=%q stderr=%q", code, out, stderr)
	}
	for _, p := range []string{bareMmd, bareMermaid, bareMd} {
		out, stderr, code = invoke(t, "", "check", "--output-format", "json", p)
		if code != 0 || stderr != "" || !strings.Contains(out, `"summary":{"files":1,`) {
			t.Fatalf("explicit %s: exit=%d stdout=%q stderr=%q", p, code, out, stderr)
		}
	}
}
