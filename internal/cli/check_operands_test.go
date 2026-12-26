package cli

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

type invocationSnapshot struct {
	stdout string
	stderr string
	code   int
}

func requireInvokeResult(t *testing.T, input string, want invocationSnapshot, args ...string) {
	t.Helper()
	stdout, stderr, code := invoke(t, input, args...)
	got := invocationSnapshot{stdout: stdout, stderr: stderr, code: code}
	if got != want {
		t.Fatalf("%v: got %+v, want %+v", args, got, want)
	}
}

func writeTestFile(t *testing.T, path, body string) {
	t.Helper()
	if err := os.WriteFile(path, []byte(body), 0o600); err != nil {
		t.Fatal(err)
	}
}

func requireFileContent(t *testing.T, path, want string) {
	t.Helper()
	got, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if string(got) != want {
		t.Fatalf("%s: got %q, want %q", path, string(got), want)
	}
}

func requireCheckSummary(t *testing.T, operand string, files int) {
	t.Helper()
	stdout, stderr, code := invoke(t, "", "check", "--output-format", "json", operand)
	want := fmt.Sprintf(`"summary":{"files":%d,`, files)
	if code != 0 || stderr != "" || !strings.Contains(stdout, want) {
		t.Fatalf("%s: exit=%d stdout=%q stderr=%q, want summary %q", operand, code, stdout, stderr, want)
	}
}

func TestCheckAndLintRejectRepeatedStdinBeforeFixing(t *testing.T) {
	dir := t.TempDir()
	writable := filepath.Join(dir, "fixable.mmd")
	const original = "flowchart LR\n  A -> B\n"
	writeTestFile(t, writable, original)
	for _, args := range [][]string{
		{"check", "-", "-"},
		{"lint", "-", "-"},
		{"lint", "--fix", "-", writable, "-"},
	} {
		requireInvokeResult(t, original, invocationSnapshot{stderr: "stdin (-) may be given at most once\n", code: 2}, args...)
	}
	requireFileContent(t, writable, original)

	stdout, stderr, code := invoke(t, original, "lint", "--fix", "-")
	if code != 0 || stderr != "" || !strings.Contains(stdout, "A --> B") {
		t.Fatalf("single stdin fix failed: exit=%d stdout=%q stderr=%q", code, stdout, stderr)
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

func prepareBareExtensionFixture(t *testing.T, dir string) (string, string, string) {
	t.Helper()
	hiddenDir := filepath.Join(dir, ".hidden")
	if err := os.MkdirAll(hiddenDir, 0o700); err != nil {
		t.Fatal(err)
	}
	writeTestFile(t, filepath.Join(hiddenDir, "ignored.mmd"), "flowchart LR\n  A[broken\n")
	bareMmd := filepath.Join(dir, ".mmd")
	bareMermaid := filepath.Join(dir, ".mermaid")
	bareMd := filepath.Join(dir, ".md")
	normal := filepath.Join(dir, "normal.mmd")
	for _, p := range []string{bareMmd, bareMermaid, normal} {
		writeTestFile(t, p, "flowchart LR\n  A --> B\n")
	}
	writeTestFile(t, bareMd, "# Title\n\n```mermaid\nflowchart LR\n  A --> B\n```\n")
	return bareMmd, bareMermaid, bareMd
}

func TestBareExtensionFilenamesAndHiddenDirectoryExclusions(t *testing.T) {
	dir := t.TempDir()
	bareMmd, bareMermaid, bareMd := prepareBareExtensionFixture(t, dir)
	requireCheckSummary(t, dir, 4)
	for _, p := range []string{bareMmd, bareMermaid, bareMd} {
		requireCheckSummary(t, p, 1)
	}
}

func TestDirectoryScanAcceptsUppercaseSourceSuffixes(t *testing.T) {
	dir := t.TempDir()
	writeTestFile(t, filepath.Join(dir, "upper.MMD"), "flowchart LR\n  A --> B\n")
	writeTestFile(t, filepath.Join(dir, "guide.MD"), "# Title\n\n```mermaid\nflowchart LR\n  A --> B\n```\n")
	requireCheckSummary(t, dir, 2)
}

func TestCheckPathsResolveParentSymlinksBeforeCleaning(t *testing.T) {
	dir := t.TempDir()
	target := filepath.Join(dir, "target")
	subdir := filepath.Join(target, "sub")
	if err := os.MkdirAll(subdir, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(subdir, filepath.Join(dir, "link")); err != nil {
		t.Skipf("symlink unavailable: %v", err)
	}
	right := filepath.Join(target, "right.mmd")
	writeTestFile(t, right, "flowchart LR\n  A --> B\n")
	writeTestFile(t, filepath.Join(dir, "right.mmd"), "flowchart LR\n  Wrong --> File\n")

	operand := dir + string(os.PathSeparator) + "link" + string(os.PathSeparator) + ".." + string(os.PathSeparator) + "right.mmd"
	got, err := checkPaths(operand)
	if err != nil {
		t.Fatal(err)
	}
	if len(got) != 1 || got[0].display != filepath.Clean(right) {
		t.Fatalf("got %v, want %q", got, filepath.Clean(right))
	}
}

func TestRelativeSiblingScanDeduplicatesByResolvedPath(t *testing.T) {
	dir := t.TempDir()
	writeTestFile(t, filepath.Join(dir, "a.mmd"), "flowchart LR\n  A --> B\n")
	cwd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	relativeDir, err := filepath.Rel(cwd, dir)
	if err != nil {
		t.Fatal(err)
	}
	if filepath.IsAbs(relativeDir) {
		t.Fatalf("fixture did not produce a relative operand: %q", relativeDir)
	}

	got, err := collectCheckPaths([]string{relativeDir, filepath.Join(dir, "a.mmd")})
	if err != nil {
		t.Fatal(err)
	}
	want := filepath.Clean(filepath.Join(relativeDir, "a.mmd"))
	if len(got) != 1 || got[0] != want {
		t.Fatalf("got %v, want %q", got, want)
	}
}

func TestResolvedPathKeyUsesFilesystemParentFromSymlinkedWorkingDirectory(t *testing.T) {
	dir := t.TempDir()
	actual := filepath.Join(dir, "target", "cwd")
	if err := os.MkdirAll(actual, 0o700); err != nil {
		t.Fatal(err)
	}
	link := filepath.Join(dir, "link")
	if err := os.Symlink(actual, link); err != nil {
		t.Skipf("symlink unavailable: %v", err)
	}
	right := filepath.Join(dir, "target", "right.mmd")
	writeTestFile(t, right, "flowchart LR\n  A --> B\n")
	writeTestFile(t, filepath.Join(dir, "right.mmd"), "flowchart LR\n  Wrong --> File\n")

	original, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	if err := os.Chdir(link); err != nil {
		t.Fatal(err)
	}
	defer func() {
		if err := os.Chdir(original); err != nil {
			t.Errorf("restore working directory: %v", err)
		}
	}()
	t.Setenv("PWD", link)

	got, err := resolvedPathKey("../right.mmd")
	if err != nil {
		t.Fatal(err)
	}
	resolvedRight, err := filepath.EvalSymlinks(right)
	if err != nil {
		t.Fatal(err)
	}
	want := filepath.Clean(resolvedRight)
	if got != want {
		t.Fatalf("got %q, want filesystem-selected %q", got, want)
	}
}

func TestNestedOperandDeduplicatesAcrossSortedOutputs(t *testing.T) {
	cwd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	root, err := os.MkdirTemp(cwd, "zdedupe-")
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = os.RemoveAll(root) }()
	writeTestFile(t, filepath.Join(root, "a.mmd"), "flowchart LR\n  A --> B\n")
	interposerFile, err := os.CreateTemp(cwd, "0-check-dedupe-interposer-*.mmd")
	if err != nil {
		t.Fatal(err)
	}
	interposer := interposerFile.Name()
	if err := interposerFile.Close(); err != nil {
		t.Fatal(err)
	}
	writeTestFile(t, interposer, "flowchart LR\n  C --> D\n")
	defer func() { _ = os.Remove(interposer) }()

	relativeRoot := filepath.Base(root)
	got, err := collectCheckPaths([]string{relativeRoot, filepath.Base(interposer), filepath.Join(root, "a.mmd")})
	if err != nil {
		t.Fatal(err)
	}
	want := filepath.Clean(filepath.Join(relativeRoot, "a.mmd"))
	if len(got) != 2 || got[0] != filepath.Base(interposer) || got[1] != want {
		t.Fatalf("got %v, want [%s %s]", got, filepath.Base(interposer), want)
	}
}
