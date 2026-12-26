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
	ttyOut := filepath.Join(dir, "tty.txt")
	pipeOut := filepath.Join(dir, "pipe.txt")
	forcedOut := filepath.Join(dir, "forced.txt")
	alwaysOut := filepath.Join(dir, "always.txt")
	writeViewInput(t, inPath, "flowchart LR\n  A[Alpha] --> B[Beta]\n")

	ctx, cancel := context.WithTimeout(t.Context(), 20*time.Second)
	defer cancel()
	ptyFileCmd := exec.CommandContext(ctx, "script", "-qec", "\"$EMD_BIN\" render -e text -o \"$OUT\" \"$SOURCE\"", "/dev/null")
	ptyFileCmd.Env = []string{
		"PATH=" + os.Getenv("PATH"),
		"TERM=xterm-256color",
		"COLORTERM=truecolor",
		"EMD_BIN=" + emdBinaryPath(t),
		"OUT=" + ttyOut,
		"SOURCE=" + inPath,
	}
	if out, err := ptyFileCmd.CombinedOutput(); err != nil {
		t.Fatalf("pty file render failed: %v\n%s", err, out)
	}

	var pipeStdout, pipeStderr bytes.Buffer
	runErr := Run(t.Context(), Config{
		Args:     []string{"render", "-e", "text", "-o", pipeOut, inPath},
		Stdin:    strings.NewReader(""),
		Stdout:   &pipeStdout,
		Stderr:   &pipeStderr,
		Terminal: TerminalEnv{Term: "xterm-256color", ColorTerm: "truecolor"},
	})
	if runErr != nil || pipeStderr.Len() != 0 {
		t.Fatalf("pipe file render err=%v stderr=%q", runErr, pipeStderr.String())
	}

	ttyBytes, err := os.ReadFile(ttyOut)
	if err != nil {
		t.Fatal(err)
	}
	pipeBytes, err := os.ReadFile(pipeOut)
	if err != nil {
		t.Fatal(err)
	}
	if string(ttyBytes) != string(pipeBytes) {
		t.Fatalf("expected identical bytes for file destination under tty vs pipe:\ntty=%q\npipe=%q", ttyBytes, pipeBytes)
	}
	if strings.Contains(string(ttyBytes), "\x1b[") {
		t.Fatalf("unexpected SGR escape in auto file output: %q", ttyBytes)
	}

	// Terminal stdout without -o remains coloured under auto.
	ptyStdoutCmd := exec.CommandContext(ctx, "script", "-qec", "\"$EMD_BIN\" render -e text \"$SOURCE\"", "/dev/null")
	ptyStdoutCmd.Env = []string{
		"PATH=" + os.Getenv("PATH"),
		"TERM=xterm-256color",
		"COLORTERM=truecolor",
		"EMD_BIN=" + emdBinaryPath(t),
		"SOURCE=" + inPath,
	}
	ptyStdoutBytes, err := ptyStdoutCmd.CombinedOutput()
	if err != nil || !strings.Contains(string(ptyStdoutBytes), "\x1b[") {
		t.Fatalf("expected coloured terminal stdout under auto, err=%v out=%q", err, ptyStdoutBytes)
	}

	// CLICOLOR_FORCE=1 colours file output unless NO_COLOR is set.
	runErr = Run(t.Context(), Config{
		Args:     []string{"render", "-e", "text", "-o", forcedOut, inPath},
		Stdin:    strings.NewReader(""),
		Stdout:   &pipeStdout,
		Stderr:   &pipeStderr,
		Terminal: TerminalEnv{Term: "xterm-256color", ColorTerm: "truecolor", CLIColorForce: "1"},
	})
	forcedBytes, err := os.ReadFile(forcedOut)
	if runErr != nil || err != nil || !strings.Contains(string(forcedBytes), "\x1b[") {
		t.Fatalf("expected CLICOLOR_FORCE=1 to enable colour, err=%v out=%q", runErr, forcedBytes)
	}

	// --color always colours file output even with NO_COLOR=1.
	runErr = Run(t.Context(), Config{
		Args:     []string{"render", "-e", "text", "--color", "always", "-o", alwaysOut, inPath},
		Stdin:    strings.NewReader(""),
		Stdout:   &pipeStdout,
		Stderr:   &pipeStderr,
		Terminal: TerminalEnv{Term: "xterm-256color", ColorTerm: "truecolor", NoColor: "1"},
	})
	alwaysBytes, err := os.ReadFile(alwaysOut)
	if runErr != nil || err != nil || !strings.Contains(string(alwaysBytes), "\x1b[") {
		t.Fatalf("expected --color always to colour file output, err=%v out=%q", runErr, alwaysBytes)
	}
}

func TestMonochromePieGanttAndJourneyTextSemantics(t *testing.T) {
	pieOut, stderr, code := invoke(t, "pie showData\n  \"Equal A\" : 500\n  \"Equal B\" : 500\n  \"Tiny\" : 1\n  \"Equal A\" : 999\n", "render", "-e", "text", "--color", "never")
	if code != 0 {
		t.Fatalf("pie render failed (%d): %s", code, stderr)
	}
	idxA := strings.Index(pieOut, "Equal A [500] (50%)")
	idxB := strings.Index(pieOut, "Equal B [500] (50%)")
	idxTiny := strings.Index(pieOut, "Tiny [1] (<1%)")
	if idxA < 0 || idxB < 0 || idxTiny < 0 || !(idxA < idxB && idxB < idxTiny) {
		t.Fatalf("unexpected pie legend order/shares:\n%s", pieOut)
	}

	zeroPieOut, stderr, code := invoke(t, "pie\n  \"Zero A\" : 0\n  \"Zero B\" : 0\n", "render", "-e", "text", "--color", "never")
	if code != 0 || strings.Contains(zeroPieOut, "%") || !strings.Contains(zeroPieOut, "Zero A") || !strings.Contains(zeroPieOut, "Zero B") {
		t.Fatalf("all-zero pie should show names without percentages (%d, %q):\n%s", code, stderr, zeroPieOut)
	}

	ganttSrc := "gantt\n  dateFormat YYYY-MM-DD\n  section Release\n  Security audit :crit, done, a1, 2026-01-01, 3d\n  Live rollout :crit, active, a2, 2026-01-04, 3d\n  Plain docs :a3, 2026-01-07, 3d\n"
	ganttOut, stderr, code := invoke(t, ganttSrc, "render", "-e", "text", "--color", "never")
	if code != 0 || stderr != "" {
		t.Fatalf("gantt render failed (%d): %s", code, stderr)
	}
	if !strings.Contains(ganttOut, "Security audit [crit, done]") ||
		!strings.Contains(ganttOut, "Live rollout [crit, active]") ||
		!strings.Contains(ganttOut, "Plain docs") ||
		strings.Contains(ganttOut, "Plain docs [") {
		t.Fatalf("unexpected gantt task status suffixes:\n%s", ganttOut)
	}

	journeySrc := "journey\n  title Five Steps\n  section Flow\n    StepA: 1: Alice\n    StepB: 2: Bob\n    StepC: 3: Carol\n    StepD: 4: Dave\n    StepE: 5: Eve\n"
	journeyOut, stderr, code := invoke(t, journeySrc, "render", "-e", "text", "--color", "never")
	if code != 0 || stderr != "" {
		t.Fatalf("journey render failed (%d): %s", code, stderr)
	}
	for _, want := range []string{"1", "2", "3", "4", "5", "Alice", "Eve"} {
		if !strings.Contains(journeyOut, want) {
			t.Fatalf("missing %q in journey output:\n%s", want, journeyOut)
		}
	}
}

func TestViewMarkdownHostPositionsMissingBlocksAndEagerNavigation(t *testing.T) {
	dir := t.TempDir()
	hostPath := filepath.Join(dir, "guide.md")
	hostSrc := "# Guía de diseño — 日本語\r\n\r\n```mermaid\r\nflowchart LR\r\n  A[OK] --> B[Done]\r\n```\r\n\r\n> Nota previa:\r\n> ```mermaid\r\n> flowchart LR\r\n>   A[unclosed --> B\r\n> ```\r\n"
	writeViewInput(t, hostPath, hostSrc)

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

	twoValid := filepath.Join(dir, "two.md")
	oneValid := filepath.Join(dir, "one.md")
	emptyHost := filepath.Join(dir, "nofence.md")
	writeViewInput(t, twoValid, "```mermaid\nflowchart LR\n  A[First] --> B\n```\n\n```mermaid\nflowchart LR\n  C[Second] --> D\n```\n")
	writeViewInput(t, oneValid, "```mermaid\nflowchart LR\n  X[OnlyOne] --> Y\n```\n")
	writeViewInput(t, emptyHost, "# Plain Markdown\n\nNo diagrams yet.\n")

	navScript := filepath.Join(dir, "nav.script")
	writeViewInput(t, navScript, "key n\nsettle\n")
	navOut, navErr, navCode := invoke(t, "", "view", twoValid, "--script", navScript, "--color", "never")
	if navCode != 0 || navErr != "" || !strings.Contains(navOut, "Second") || !strings.Contains(navOut, "flowchart 2/2") {
		t.Fatalf("expected eager key n -> 2/2:\n%s", navOut)
	}

	replaceScript := filepath.Join(dir, "replace.script")
	writeViewInput(t, replaceScript, "file-change two.md\nkey p\nsettle\nfile-change one.md\nsettle\n")
	repOut, repErr, repCode := invoke(t, "", "view", oneValid, "--script", replaceScript, "--color", "never")
	if repCode != 0 || repErr != "" || !strings.Contains(repOut, "OnlyOne") || !strings.Contains(repOut, "flowchart 1/1") {
		t.Fatalf("expected clamped 1/1 after smaller replacement:\n%s", repOut)
	}

	noFenceScript := filepath.Join(dir, "nofence.script")
	writeViewInput(t, noFenceScript, "settle\n")
	emptyInitOut, _, code1 := invoke(t, "", "view", emptyHost, "--script", noFenceScript, "--color", "never")
	deleteFenceScript := filepath.Join(dir, "delete-fence.script")
	writeViewInput(t, deleteFenceScript, "settle\nfile-change nofence.md\nsettle\n")
	deletedOut, _, code2 := invoke(t, "", "view", oneValid, "--script", deleteFenceScript, "--color", "never")
	if code1 != 0 || code2 != 0 {
		t.Fatalf("missing-blocks exit codes: %d, %d", code1, code2)
	}
	if !strings.Contains(deletedOut, "no Mermaid blocks found in") ||
		strings.Contains(deletedOut, "OnlyOne") ||
		!strings.Contains(deletedOut, "E 0 errors W 0 warnings") ||
		!strings.Contains(emptyInitOut, "no Mermaid blocks found in") {
		t.Fatalf("expected missing-blocks message with 0 errors and no stale diagram:\ninit:\n%s\ndeleted:\n%s", emptyInitOut, deletedOut)
	}

	restoreScript := filepath.Join(dir, "restore-fence.script")
	writeViewInput(t, restoreScript, "settle\nfile-change nofence.md\nsettle\nfile-change one.md\nsettle\n")
	restoredOut, _, code3 := invoke(t, "", "view", oneValid, "--script", restoreScript, "--color", "never")
	if code3 != 0 || !strings.Contains(restoredOut, "OnlyOne") || !strings.Contains(restoredOut, "flowchart 1/1") {
		t.Fatalf("expected rendering to resume after fence returns:\n%s", restoredOut)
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
