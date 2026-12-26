package cli

import (
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"

	mermaid "github.com/gosuda/elegant-mermaid"
	"github.com/gosuda/elegant-mermaid/internal/cells"
	"github.com/gosuda/elegant-mermaid/internal/diag"
	"github.com/gosuda/elegant-mermaid/internal/fileerr"
	"github.com/gosuda/elegant-mermaid/internal/markdown"
	"github.com/gosuda/elegant-mermaid/internal/source"
	"golang.org/x/term"
)

func terminalWriter(v any) bool {
	f, ok := v.(*os.File)
	return ok && term.IsTerminal(int(f.Fd()))
}

func ColourEnabled(mode string, terminal bool, env TerminalEnv) bool {
	if mode != "auto" {
		return mode == "always"
	}
	if env.NoColor != "" {
		return false
	}
	if env.CLIColorForce == "1" || (env.ForceColor != "" && env.ForceColor != "0") {
		return true
	}
	if env.CLIColor == "0" || env.Term == "dumb" {
		return false
	}
	return terminal
}

func colourEnabled(mode string, cfg Config) bool {
	return ColourEnabled(mode, terminalWriter(cfg.Stdout), cfg.Terminal)
}

func renderColour(mode string, cfg Config) cells.ColorMode {
	if !colourEnabled(mode, cfg) {
		return cells.ColorNone
	}
	if slices.Contains([]string{"truecolor", "24bit"}, cfg.Terminal.ColorTerm) {
		return cells.ColorTruecolor
	}
	if strings.HasSuffix(cfg.Terminal.Term, "256color") {
		return cells.ColorANSI256
	}
	return cells.ColorANSI16
}

func darkBackground(value string) bool {
	parts := strings.Split(value, ";")
	if len(parts) < 2 {
		return false
	}
	for _, p := range parts {
		if _, err := strconv.ParseUint(p, 10, 8); err != nil {
			return false
		}
	}
	n, _ := strconv.Atoi(parts[len(parts)-1])
	return n <= 6 || n == 8
}

func writeDiagnostics(w io.Writer, path string, src []byte, ds []diag.Diagnostic, color bool) error {
	if color {
		return diag.RenderTextColour(w, path, src, ds, diag.FrameOptions{})
	}
	return diag.RenderText(w, path, src, ds, diag.FrameOptions{})
}

func checkCommand(cfg Config) error {
	o, paths, err := commandFlags("check", cfg.Args[1:])
	if err != nil {
		return err
	}
	if err = validateChoice(o.format, "--output-format", "text", "json", "sarif", "github"); err != nil {
		return err
	}
	if err = validateChoice(o.color, "--color", "auto", "always", "never"); err != nil {
		return err
	}
	inputs, err := collectCheckPaths(paths)
	if err != nil {
		return err
	}
	if len(inputs) == 0 {
		_, err = fmt.Fprintln(cfg.Stderr, "no Mermaid files found in .")
		return err
	}
	return checkInputs(cfg, o, inputs)
}

func checkInputs(cfg Config, o commandOptions, inputs []string) error {
	var err error
	var files []diag.FileDiagnostics
	failed := false
	for _, path := range inputs {
		src, e := modelSource(cfg, path)
		if e != nil {
			return e
		}
		if path == "-" {
			path = "<stdin>"
		}
		f := checkInput(path, src)
		files = append(files, f)
		failed = failed || hasErrors(f.Diagnostics)
	}
	switch o.format {
	case "json":
		_, err = cfg.Stdout.Write(diag.AppendDocument(nil, files))
	case "sarif":
		_, err = cfg.Stdout.Write(diag.AppendSARIF(nil, mermaid.Version, files))
	case "github":
		_, err = cfg.Stdout.Write(diag.AppendGitHub(nil, files))
	default:
		err = writeCheckText(cfg, files, o.color)
	}
	if err != nil {
		return err
	}
	if failed {
		return &ExitError{Code: 1}
	}
	return nil
}

func suffixFoldASCII(name, suffix string) bool {
	if len(name) < len(suffix) {
		return false
	}
	off := len(name) - len(suffix)
	for i := range len(suffix) {
		c := name[off+i]
		if 'A' <= c && c <= 'Z' {
			c += 'a' - 'A'
		}
		if c != suffix[i] {
			return false
		}
	}
	return true
}

func markdownHost(path string) bool {
	base := filepath.Base(path)
	for _, suffix := range []string{".md", ".markdown", ".mdx"} {
		if suffixFoldASCII(base, suffix) {
			return true
		}
	}
	return false
}

func checkedSourceFile(path string) bool {
	if markdownHost(path) {
		return true
	}
	base := filepath.Base(path)
	return suffixFoldASCII(base, ".mmd") || suffixFoldASCII(base, ".mermaid")
}

func checkInput(path string, src []byte) diag.FileDiagnostics {
	if !markdownHost(path) {
		f, _ := parseDiagram(path, src)
		return f
	}
	src, firstBad := source.RepairUTF8(src)
	host := diag.FileDiagnostics{Path: path, Source: src}
	if firstBad >= 0 {
		host.Diagnostics = append(host.Diagnostics, diag.Diagnostic{
			Code: "source/invalid-utf8", Severity: diag.SeverityError,
			Message: "invalid UTF-8 at byte " + strconv.Itoa(firstBad),
			Span:    source.Span{Start: firstBad, End: firstBad + len("\uFFFD")},
			Help:    "Save the source as UTF-8.",
		})
	}
	for _, block := range markdown.Blocks(src) {
		f, _ := parseDiagram(path, block.Source)
		for _, d := range f.Diagnostics {
			host.Diagnostics = append(host.Diagnostics, hostDiagnostic(block, d))
		}
	}
	diag.Sort(host.Diagnostics)
	return host
}

func hostDiagnostic(block markdown.Block, d diag.Diagnostic) diag.Diagnostic {
	d.Span = hostSpan(block, d.Span)
	for i := range d.Related {
		d.Related[i].Span = hostSpan(block, d.Related[i].Span)
	}
	for i := range d.Fixes {
		for j := range d.Fixes[i].Edits {
			edit := &d.Fixes[i].Edits[j]
			edit.Span = hostSpan(block, edit.Span)
		}
	}
	return d
}

func hostSpan(block markdown.Block, span source.Span) source.Span {
	return source.Span{Start: block.HostOffset(span.Start), End: block.HostOffset(span.End)}
}

func writeCheckText(cfg Config, files []diag.FileDiagnostics, color string) error {
	for _, f := range files {
		if err := writeDiagnostics(cfg.Stdout, f.Path, f.Source, f.Diagnostics, colourEnabled(color, cfg)); err != nil {
			return err
		}
	}
	return nil
}

func checkedRoot(path string) (string, bool, error) {
	info, err := os.Lstat(path)
	if err != nil {
		return "", false, fileerr.Read(path, err)
	}
	if info.Mode()&os.ModeSymlink != 0 {
		return "", false, nil
	}
	resolved, err := filepath.EvalSymlinks(path)
	if err != nil {
		return "", false, fileerr.Read(path, err)
	}
	return resolved, true, nil
}

type checkInputPath struct {
	key     string
	display string
}

func absoluteForEval(path string) (string, error) {
	if filepath.IsAbs(path) {
		return path, nil
	}
	if runtime.GOOS == "windows" {
		return filepath.Abs(path)
	}
	wd, err := os.Getwd()
	if err != nil {
		return "", err
	}
	if strings.HasSuffix(wd, string(os.PathSeparator)) {
		return wd + path, nil
	}
	return wd + string(os.PathSeparator) + path, nil
}

func resolvedPathKey(path string) (string, error) {
	absolute, err := absoluteForEval(path)
	if err != nil {
		return "", fileerr.Read(path, err)
	}
	resolved, err := filepath.EvalSymlinks(absolute)
	if err != nil {
		return "", fileerr.Read(path, err)
	}
	return filepath.Clean(resolved), nil
}

func checkPaths(path string) ([]checkInputPath, error) {
	if path == "-" {
		return []checkInputPath{{key: path, display: path}}, nil
	}
	path, ok, err := checkedRoot(path)
	if err != nil || !ok {
		return nil, err
	}
	var paths []checkInputPath
	err = filepath.WalkDir(path, visitCheckPath(path, &paths))
	return paths, err
}

func visitCheckDir(root, p string, d fs.DirEntry) error {
	if p != root && (strings.HasPrefix(d.Name(), ".") || d.Name() == "node_modules" || d.Name() == "target") {
		return filepath.SkipDir
	}
	return nil
}

func visitCheckFile(p string, paths *[]checkInputPath) error {
	if !checkedSourceFile(p) {
		return nil
	}
	key, err := resolvedPathKey(p)
	if err != nil {
		return err
	}
	*paths = append(*paths, checkInputPath{key: key, display: filepath.Clean(p)})
	return nil
}

func visitCheckPath(root string, paths *[]checkInputPath) fs.WalkDirFunc {
	return func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return fileerr.Read(p, err)
		}
		if d.Type()&os.ModeSymlink != 0 {
			return nil
		}
		if d.IsDir() {
			return visitCheckDir(root, p, d)
		}
		return visitCheckFile(p, paths)
	}
}

func compactCheckInputs(inputs []checkInputPath) []string {
	seen := make(map[string]struct{}, len(inputs))
	outputs := make([]string, 0, len(inputs))
	for _, input := range inputs {
		if _, duplicate := seen[input.key]; duplicate {
			continue
		}
		seen[input.key] = struct{}{}
		outputs = append(outputs, input.display)
	}
	slices.Sort(outputs)
	return outputs
}

func collectCheckPaths(paths []string) ([]string, error) {
	stdinCount := 0
	for _, path := range paths {
		if path == "-" {
			stdinCount++
			if stdinCount > 1 {
				return nil, errors.New("stdin (-) may be given at most once")
			}
		}
	}
	implicit := len(paths) == 0
	if implicit {
		paths = []string{"."}
	}
	var inputs []checkInputPath
	for _, path := range paths {
		found, err := checkPaths(path)
		if err != nil {
			return nil, err
		}
		if len(found) == 0 && !implicit {
			return nil, fmt.Errorf("no Mermaid files found in %s", path)
		}
		inputs = append(inputs, found...)
	}
	return compactCheckInputs(inputs), nil
}
