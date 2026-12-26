package cli

import (
	"bytes"
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func emdBinaryPath(t *testing.T) string {
	t.Helper()
	path := os.Getenv("EMD_BIN")
	if path == "" {
		t.Fatal("EMD_BIN is not set; run just go-check")
	}
	return path
}

func TestRenderFileDestinationAutoColourReproducible(t *testing.T) {
	dir := t.TempDir()
	inPath := filepath.Join(dir, "demo.mmd")
	writeViewInput(t, inPath, "flowchart LR\n  A[Alpha] --> B[Beta]\n")
	ctx, cancel := context.WithTimeout(t.Context(), 20*time.Second)
	defer cancel()

	ttyOut := filepath.Join(dir, "tty.txt")
	renderPTYFile(t, ctx, inPath, ttyOut)
	pipeOut := filepath.Join(dir, "pipe.txt")
	pipeBytes := renderPipeFile(t, inPath, pipeOut)
	assertAutoFileBytes(t, ttyOut, pipeBytes)
	assertPTYStdoutColored(t, ctx, inPath)
	assertForcedFileColour(t, inPath, filepath.Join(dir, "forced.txt"))
	assertAlwaysFileColour(t, inPath, filepath.Join(dir, "always.txt"))
}

func renderPTYFile(t *testing.T, ctx context.Context, inPath, outPath string) {
	t.Helper()
	cmd := exec.CommandContext(ctx, "script", "-qec", "\"$EMD_BIN\" render -e text -o \"$OUT\" \"$SOURCE\"", "/dev/null")
	cmd.Env = terminalCommandEnv(t, inPath, outPath)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("pty file render failed: %v\n%s", err, out)
	}
}

func terminalCommandEnv(t *testing.T, source, out string) []string {
	t.Helper()
	env := []string{
		"PATH=" + os.Getenv("PATH"),
		"TERM=xterm-256color",
		"COLORTERM=truecolor",
		"EMD_BIN=" + emdBinaryPath(t),
		"SOURCE=" + source,
	}
	if out != "" {
		env = append(env, "OUT="+out)
	}
	return env
}

func renderPipeFile(t *testing.T, inPath, outPath string) []byte {
	t.Helper()
	var stdout, stderr bytes.Buffer
	runErr := Run(t.Context(), Config{
		Args:     []string{"render", "-e", "text", "-o", outPath, inPath},
		Stdin:    strings.NewReader(""),
		Stdout:   &stdout,
		Stderr:   &stderr,
		Terminal: TerminalEnv{Term: "xterm-256color", ColorTerm: "truecolor"},
	})
	if runErr != nil || stderr.Len() != 0 {
		t.Fatalf("pipe file render err=%v stderr=%q", runErr, stderr.String())
	}
	body, err := os.ReadFile(outPath)
	if err != nil {
		t.Fatal(err)
	}
	return body
}

func assertAutoFileBytes(t *testing.T, ttyPath string, pipeBytes []byte) {
	t.Helper()
	ttyBytes, err := os.ReadFile(ttyPath)
	if err != nil {
		t.Fatal(err)
	}
	if string(ttyBytes) != string(pipeBytes) {
		t.Fatalf("expected identical bytes for file destination under tty vs pipe:\ntty=%q\npipe=%q", ttyBytes, pipeBytes)
	}
	if strings.Contains(string(ttyBytes), "\x1b[") {
		t.Fatalf("unexpected SGR escape in auto file output: %q", ttyBytes)
	}
}

func assertPTYStdoutColored(t *testing.T, ctx context.Context, inPath string) {
	t.Helper()
	cmd := exec.CommandContext(ctx, "script", "-qec", "\"$EMD_BIN\" render -e text \"$SOURCE\"", "/dev/null")
	cmd.Env = terminalCommandEnv(t, inPath, "")
	out, err := cmd.CombinedOutput()
	if err != nil || !strings.Contains(string(out), "\x1b[") {
		t.Fatalf("expected coloured terminal stdout under auto, err=%v out=%q", err, out)
	}
}

func renderColouredFile(t *testing.T, terminal TerminalEnv, colour, inPath, outPath string) ([]byte, error) {
	t.Helper()
	args := []string{"render", "-e", "text"}
	if colour != "" {
		args = append(args, "--color", colour)
	}
	args = append(args, "-o", outPath, inPath)
	var stdout, stderr bytes.Buffer
	runErr := Run(t.Context(), Config{
		Args:     args,
		Stdin:    strings.NewReader(""),
		Stdout:   &stdout,
		Stderr:   &stderr,
		Terminal: terminal,
	})
	body, err := os.ReadFile(outPath)
	return body, firstError(runErr, err)
}

func firstError(a, b error) error {
	if a != nil {
		return a
	}
	return b
}

func assertForcedFileColour(t *testing.T, inPath, outPath string) {
	t.Helper()
	terminal := TerminalEnv{Term: "xterm-256color", ColorTerm: "truecolor", CLIColorForce: "1"}
	body, err := renderColouredFile(t, terminal, "", inPath, outPath)
	if err != nil || !strings.Contains(string(body), "\x1b[") {
		t.Fatalf("expected CLICOLOR_FORCE=1 to enable colour, err=%v out=%q", err, body)
	}
}

func assertAlwaysFileColour(t *testing.T, inPath, outPath string) {
	t.Helper()
	terminal := TerminalEnv{Term: "xterm-256color", ColorTerm: "truecolor", NoColor: "1"}
	body, err := renderColouredFile(t, terminal, "always", inPath, outPath)
	if err != nil || !strings.Contains(string(body), "\x1b[") {
		t.Fatalf("expected --color always to colour file output, err=%v out=%q", err, body)
	}
}

func TestMonochromePieGanttAndJourneyTextSemantics(t *testing.T) {
	assertMonochromePie(t)
	assertMonochromeGantt(t)
	assertMonochromeJourney(t)
}

func assertMonochromePie(t *testing.T) {
	t.Helper()
	assertOrderedPie(t)
	assertZeroPie(t)
}

func assertOrderedPie(t *testing.T) {
	t.Helper()
	pieOut, stderr, code := invoke(t, "pie showData\n  \"Equal A\" : 500\n  \"Equal B\" : 500\n  \"Tiny\" : 1\n  \"Equal A\" : 999\n", "render", "-e", "text", "--color", "never")
	if code != 0 {
		t.Fatalf("pie render failed (%d): %s", code, stderr)
	}
	idxA := strings.Index(pieOut, "Equal A [500] (50%)")
	idxB := strings.Index(pieOut, "Equal B [500] (50%)")
	idxTiny := strings.Index(pieOut, "Tiny [1] (<1%)")
	if idxA < 0 || idxB < 0 || idxTiny < 0 || idxA >= idxB || idxB >= idxTiny {
		t.Fatalf("unexpected pie legend order/shares:\n%s", pieOut)
	}
}

func assertZeroPie(t *testing.T) {
	t.Helper()
	zeroPieOut, stderr, code := invoke(t, "pie\n  \"Zero A\" : 0\n  \"Zero B\" : 0\n", "render", "-e", "text", "--color", "never")
	if code != 0 {
		t.Fatalf("zero pie render failed (%d): %s", code, stderr)
	}
	if strings.Contains(zeroPieOut, "%") || !strings.Contains(zeroPieOut, "Zero A") || !strings.Contains(zeroPieOut, "Zero B") {
		t.Fatalf("all-zero pie should show names without percentages:\n%s", zeroPieOut)
	}
}

func assertMonochromeGantt(t *testing.T) {
	t.Helper()
	src := "gantt\n  dateFormat YYYY-MM-DD\n  section Release\n  Security audit :crit, done, a1, 2026-01-01, 3d\n  Live rollout :crit, active, a2, 2026-01-04, 3d\n  Plain docs :a3, 2026-01-07, 3d\n"
	out, stderr, code := invoke(t, src, "render", "-e", "text", "--color", "never")
	if code != 0 || stderr != "" {
		t.Fatalf("gantt render failed (%d): %s", code, stderr)
	}
	if !strings.Contains(out, "Security audit [crit, done]") ||
		!strings.Contains(out, "Live rollout [crit, active]") ||
		!strings.Contains(out, "Plain docs") ||
		strings.Contains(out, "Plain docs [") {
		t.Fatalf("unexpected gantt task status suffixes:\n%s", out)
	}
}

func assertMonochromeJourney(t *testing.T) {
	t.Helper()
	src := "journey\n  title Five Steps\n  section Flow\n    StepA: 1: Alice\n    StepB: 2: Bob\n    StepC: 3: Carol\n    StepD: 4: Dave\n    StepE: 5: Eve\n"
	out, stderr, code := invoke(t, src, "render", "-e", "text", "--color", "never")
	if code != 0 || stderr != "" {
		t.Fatalf("journey render failed (%d): %s", code, stderr)
	}
	for _, want := range []string{"1", "2", "3", "4", "5", "Alice", "Eve"} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in journey output:\n%s", want, out)
		}
	}
}

func TestViewMarkdownHostPositionsMissingBlocksAndEagerNavigation(t *testing.T) {
	dir := t.TempDir()
	hostPath := filepath.Join(dir, "guide.md")
	writeViewInput(t, hostPath, "# Guía de diseño — 日本語\r\n\r\n```mermaid\r\nflowchart LR\r\n  A[OK] --> B[Done]\r\n```\r\n\r\n> Nota previa:\r\n> ```mermaid\r\n> flowchart LR\r\n>   A[unclosed --> B\r\n> ```\r\n")
	assertMarkdownHostPositions(t, dir, hostPath)

	twoValid := filepath.Join(dir, "two.md")
	oneValid := filepath.Join(dir, "one.md")
	emptyHost := filepath.Join(dir, "nofence.md")
	writeMarkdownViewFixtures(t, twoValid, oneValid, emptyHost)
	assertEagerMarkdownNavigation(t, dir, twoValid)
	assertMarkdownReplacementClamp(t, dir, oneValid)
	assertMarkdownMissingBlocks(t, dir, oneValid, emptyHost)
	assertMarkdownRestoredFence(t, dir, oneValid)
}

func assertMarkdownHostPositions(t *testing.T, dir, hostPath string) {
	t.Helper()
	checkOut, checkErr, checkCode := invoke(t, "", "check", "--color", "never", hostPath)
	if checkCode != 1 || checkErr != "" {
		t.Fatalf("check exit=%d stderr=%q out=%q", checkCode, checkErr, checkOut)
	}
	scriptPath := filepath.Join(dir, "host.script")
	writeViewInput(t, scriptPath, "settle\nkey n\nsettle\nkey d\n")
	viewOut, viewErr, viewCode := invoke(t, "", "view", hostPath, "--script", scriptPath, "--color", "never")
	if viewCode != 0 || viewErr != "" {
		t.Fatalf("view exit=%d stderr=%q", viewCode, viewErr)
	}
	if !strings.Contains(checkOut, ":11:6:") || !strings.Contains(viewOut, "11:6 ") {
		t.Fatalf("expected matching host line:col 11:6 in check and view:\ncheck:\n%s\nview:\n%s", checkOut, viewOut)
	}
}

func writeMarkdownViewFixtures(t *testing.T, twoValid, oneValid, emptyHost string) {
	t.Helper()
	writeViewInput(t, twoValid, "```mermaid\nflowchart LR\n  A[First] --> B\n```\n\n```mermaid\nflowchart LR\n  C[Second] --> D\n```\n")
	writeViewInput(t, oneValid, "```mermaid\nflowchart LR\n  X[OnlyOne] --> Y\n```\n")
	writeViewInput(t, emptyHost, "# Plain Markdown\n\nNo diagrams yet.\n")
}

func assertEagerMarkdownNavigation(t *testing.T, dir, twoValid string) {
	t.Helper()
	navScript := filepath.Join(dir, "nav.script")
	writeViewInput(t, navScript, "key n\nsettle\n")
	navOut, navErr, navCode := invoke(t, "", "view", twoValid, "--script", navScript, "--color", "never")
	if navCode != 0 || navErr != "" || !strings.Contains(navOut, "Second") || !strings.Contains(navOut, "flowchart 2/2") {
		t.Fatalf("expected eager key n -> 2/2:\n%s", navOut)
	}
}

func assertMarkdownReplacementClamp(t *testing.T, dir, oneValid string) {
	t.Helper()
	replaceScript := filepath.Join(dir, "replace.script")
	writeViewInput(t, replaceScript, "file-change two.md\nkey p\nsettle\nfile-change one.md\nsettle\n")
	repOut, repErr, repCode := invoke(t, "", "view", oneValid, "--script", replaceScript, "--color", "never")
	if repCode != 0 || repErr != "" || !strings.Contains(repOut, "OnlyOne") || !strings.Contains(repOut, "flowchart 1/1") {
		t.Fatalf("expected clamped 1/1 after smaller replacement:\n%s", repOut)
	}
}

func assertMarkdownMissingBlocks(t *testing.T, dir, oneValid, emptyHost string) {
	t.Helper()
	emptyInitOut, code1 := runMarkdownScript(t, dir, emptyHost, "nofence.script", "settle\n")
	deletedOut, code2 := runMarkdownScript(t, dir, oneValid, "delete-fence.script", "settle\nfile-change nofence.md\nsettle\n")
	if code1 != 0 || code2 != 0 {
		t.Fatalf("missing-blocks exit codes: %d, %d", code1, code2)
	}
	if !strings.Contains(deletedOut, "no Mermaid blocks found in") ||
		strings.Contains(deletedOut, "OnlyOne") ||
		!strings.Contains(deletedOut, "E 0 errors W 0 warnings") ||
		!strings.Contains(emptyInitOut, "no Mermaid blocks found in") {
		t.Fatalf("expected missing-blocks message with 0 errors and no stale diagram:\ninit:\n%s\ndeleted:\n%s", emptyInitOut, deletedOut)
	}
}

func runMarkdownScript(t *testing.T, dir, input, name, commands string) (string, int) {
	t.Helper()
	script := filepath.Join(dir, name)
	writeViewInput(t, script, commands)
	out, _, code := invoke(t, "", "view", input, "--script", script, "--color", "never")
	return out, code
}

func assertMarkdownRestoredFence(t *testing.T, dir, oneValid string) {
	t.Helper()
	restoredOut, code := runMarkdownScript(t, dir, oneValid, "restore-fence.script", "settle\nfile-change nofence.md\nsettle\nfile-change one.md\nsettle\n")
	if code != 0 || !strings.Contains(restoredOut, "OnlyOne") || !strings.Contains(restoredOut, "flowchart 1/1") {
		t.Fatalf("expected rendering to resume after fence returns:\n%s", restoredOut)
	}
}

func TestViewMarkdownFencePreservesInvalidUTF8Diagnostic(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "bad.md")
	writeViewInput(t, path, "# Demo\n\n```mermaid\nflowchart LR\n  A[bad\xff] --> B\n```\n")
	script := filepath.Join(dir, "settle.script")
	writeViewInput(t, script, "settle\n")
	frame, stderr, code := invoke(t, "", "view", path, "--script", script, "--color", "never")
	if code != 0 || stderr != "" || !strings.Contains(frame, "source/invalid-utf8") {
		t.Fatalf("expected source/invalid-utf8 in viewer diagnostics: code=%d stderr=%q\n%s", code, stderr, frame)
	}
}

func TestViewDiagnosticsNavigationAtMinimum20x5PreservesDiagramPan(t *testing.T) {
	dir := t.TempDir()
	goodPath := filepath.Join(dir, "wide.mmd")
	badPath := filepath.Join(dir, "two-errors.mmd")
	writeViewInput(t, goodPath, "flowchart LR\n  A[StartAlpha] --> B[Bravo] --> C[Charlie] --> D[Delta] --> E[Echo] --> F[FoxtrotEnd]\n")
	writeViewInput(t, badPath, "flowchart LR\n  A[unclosed_first_label --> B\n  C[unclosed_second_label --> D\n")

	readFirst := filepath.Join(dir, "first.script")
	writeViewInput(t, readFirst, "settle\nkey l\nkey l\nkey l\nkey l\nkey l\nfile-change two-errors.mmd\nsettle\nresize 20 5\nkey d\n")
	frameFirst, stderr, code := invoke(t, "", "view", goodPath, "--script", readFirst, "--color", "never")
	if code != 0 || stderr != "" {
		t.Fatalf("exit=%d stderr=%q", code, stderr)
	}
	assertViewDimensions(t, frameFirst, 20, 5)
	if strings.Contains(frameFirst, "... 2 more") || !strings.Contains(frameFirst, "error flowchart/") {
		t.Fatalf("20x5 single slot must show selected diagnostic rather than '... 2 more':\n%s", frameFirst)
	}

	readSecondTail := filepath.Join(dir, "second-tail.script")
	writeViewInput(t, readSecondTail, "settle\nkey l\nkey l\nkey l\nkey l\nkey l\nfile-change two-errors.mmd\nsettle\nresize 20 5\nkey d\nkey j\nkey l\nkey l\nkey l\nkey l\nkey l\nkey l\nkey l\nkey l\nkey l\nkey l\nkey l\n")
	frameSecondTail, stderr, code := invoke(t, "", "view", goodPath, "--script", readSecondTail, "--color", "never")
	if code != 0 || stderr != "" {
		t.Fatalf("exit=%d stderr=%q", code, stderr)
	}
	assertViewDimensions(t, frameSecondTail, 20, 5)
	if !strings.Contains(frameSecondTail, "do not match") {
		t.Fatalf("expected horizontal scroll on second diagnostic to reveal tail message:\n%s", frameSecondTail)
	}

	baselineScript := filepath.Join(dir, "baseline.script")
	writeViewInput(t, baselineScript, "settle\nkey l\nkey l\nkey l\nkey l\nkey l\nfile-change two-errors.mmd\nsettle\nresize 20 5\nresize 80 24\n")
	baselineFrame, _, _ := invoke(t, "", "view", goodPath, "--script", baselineScript, "--color", "never")

	withPanelNavScript := filepath.Join(dir, "with-panel.script")
	writeViewInput(t, withPanelNavScript, "settle\nkey l\nkey l\nkey l\nkey l\nkey l\nfile-change two-errors.mmd\nsettle\nresize 20 5\nkey d\nkey j\nkey l\nkey l\nkey 0\nresize 80 24\nkey esc\n")
	afterPanelFrame, _, _ := invoke(t, "", "view", goodPath, "--script", withPanelNavScript, "--color", "never")
	if afterPanelFrame != baselineFrame {
		t.Fatalf("panel navigation changed diagram pan offset!\nafter:\n%s\nbaseline:\n%s", afterPanelFrame, baselineFrame)
	}
}
