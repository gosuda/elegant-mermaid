package lint

import (
	"bytes"
	"errors"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	"github.com/gosuda/elegant-mermaid/internal/gen"
	"github.com/gosuda/elegant-mermaid/internal/layout"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

const ruleCasesDir = "../../spec/golden/rules"

type ruleCase struct {
	path string
	code string
	name string
}

func ruleCases(t *testing.T) []ruleCase {
	t.Helper()
	paths, err := filepath.Glob(filepath.Join(ruleCasesDir, "*", "*.mmd"))
	require.NoError(t, err)
	require.NotEmpty(t, paths)
	out := make([]ruleCase, 0, len(paths))
	for _, path := range paths {
		name := filepath.Base(path)
		rule, _, _ := strings.Cut(strings.TrimSuffix(name, ".mmd"), ".")
		out = append(out, ruleCase{path: path, code: filepath.Base(filepath.Dir(path)) + "/" + rule, name: name})
	}
	return out
}

func ruleCaseText(t *testing.T, name string, src []byte) []byte {
	t.Helper()
	report := LintSource(src, Config{})
	text, err := Render(FormatText, []diag.FileDiagnostics{{Path: name, Source: report.Source, Diagnostics: report.Diagnostics}}, RenderOptions{})
	require.NoError(t, err)
	return text
}

func modelDump(src []byte) (string, bool) {
	d := layout.ParseDiagram(src)
	if countAtLeast(d.Diagnostics, diag.SeverityError) > 0 {
		return "", false
	}
	in, err := d.Input(scene.ProfileVector, scene.Options{})
	if err != nil {
		return "", false
	}
	var out strings.Builder
	if layout.WriteModelDump(&out, in) != nil {
		return "", false
	}
	return out.String(), true
}

func expectFile(t *testing.T, path string, got []byte, present, update bool) {
	t.Helper()
	if update {
		if present {
			require.NoError(t, os.WriteFile(path, got, 0o600))
		} else if err := os.Remove(path); err != nil && !errors.Is(err, fs.ErrNotExist) {
			t.Fatal(err)
		}
		return
	}
	want, err := os.ReadFile(path)
	if !present {
		require.ErrorIs(t, err, fs.ErrNotExist, "%s must not exist: the safe fixes leave the source unchanged", path)
		return
	}
	require.NoError(t, err, "%s is missing; run EMD_UPDATE_RULE_CASES=1 go test -run TestRuleCases ./internal/lint", path)
	require.Equal(t, string(want), string(got), path)
}

func requireFixClass(t *testing.T, src, after []byte) {
	t.Helper()
	if errs := countAtLeast(layout.ParseDiagram(src).Diagnostics, diag.SeverityError); errs > 0 {
		require.Less(t, countAtLeast(layout.ParseDiagram(after).Diagnostics, diag.SeverityError), errs, "a safe fix on a source with a syntax error must remove an error, not move it")
		return
	}
	before, parses := modelDump(src)
	if !parses {
		return
	}
	dumped, _ := modelDump(after)
	require.Equal(t, before, dumped, "a safe fix on a source without syntax errors must keep the model dump")
}

func TestRuleCases(t *testing.T) {
	update := os.Getenv("EMD_UPDATE_RULE_CASES") == "1"
	shown, fixed := map[string]bool{}, map[string]bool{}
	for _, c := range ruleCases(t) {
		t.Run(c.code+"/"+c.name, func(t *testing.T) {
			_, known := Describe(c.code)
			require.True(t, known, "the case directory and file name must name a registry code")
			src, err := os.ReadFile(c.path)
			require.NoError(t, err)
			text := ruleCaseText(t, c.name, src)
			require.Contains(t, string(text), "["+c.code+"]", "the case must show its own rule")
			shown[c.code] = true
			base := strings.TrimSuffix(c.path, ".mmd")
			expectFile(t, base+".text", text, true, update)
			after, _ := ApplyFixes(src, Config{}, diag.FixSafe)
			changed := !bytes.Equal(after, src)
			expectFile(t, base+".fixed", after, changed, update)
			if own := withCode(LintSource(src, Config{}).Diagnostics, c.code); slices.ContainsFunc(own, func(d diag.Diagnostic) bool { return len(d.Fixes) > 0 }) {
				require.True(t, changed, "the fix of %s changes nothing", c.code)
				require.Less(t, len(withCode(LintSource(after, Config{}).Diagnostics, c.code)), len(own), "the fix leaves %s in place", c.code)
				fixed[c.code] = true
			}
			if changed {
				requireFixClass(t, src, after)
			}
		})
	}
	for _, row := range gen.LintRules {
		if row.Source != "own" || row.Status == "rejected" || row.Severity == severityOff {
			continue
		}
		require.True(t, shown[row.Code], "%s has no rule case under spec/golden/rules", row.Code)
		require.True(t, row.FixSafety == "none" || fixed[row.Code], "%s has fix_safety %s but no rule case with a .fixed file", row.Code, row.FixSafety)
	}
}
