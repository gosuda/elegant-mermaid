package gen_test

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	"github.com/gosuda/elegant-mermaid/internal/layout"
	"github.com/gosuda/elegant-mermaid/tools/randgraph/gen"
)

func execTempDir(t *testing.T) string {
	t.Helper()
	base := ""
	if info, err := os.Stat("/tmp"); err == nil && info.IsDir() {
		base = "/tmp"
	}
	dir, err := os.MkdirTemp(base, "emd-randgraph-test-*")
	require.NoError(t, err)
	t.Cleanup(func() { _ = os.RemoveAll(dir) })
	return dir
}

func TestAllSevenFamiliesAccountFor14000AcceptedDistinctInputs(t *testing.T) {
	root := t.TempDir()
	require.NoError(t, gen.WriteAllFamilies(root))
	total, err := gen.ValidateAllManifests(root)
	require.NoError(t, err)
	require.Equal(t, 14000, total)

	for _, family := range gen.Families() {
		for _, idx := range []int{0, 1, 511, 1024, 1999} {
			src, srcErr := gen.Source(family, idx)
			require.NoError(t, srcErr)
			parsed := layout.ParseDiagram([]byte(src))
			for _, d := range parsed.Diagnostics {
				require.NotEqual(t, diag.SeverityError, d.Severity, "family=%s case=%04d diagnostic=%v", family, idx, d)
			}
		}
	}
}

func TestValidateAllManifestsRejectsDuplicateSourceContent(t *testing.T) {
	root := t.TempDir()
	require.NoError(t, gen.WriteAllFamilies(root))
	first := filepath.Join(root, "corpus", ".cache", "random", "lanes", "0037.mmd")
	second := filepath.Join(root, "corpus", ".cache", "random", "lanes", "0058.mmd")
	body, err := os.ReadFile(first)
	require.NoError(t, err)
	require.NoError(t, os.WriteFile(second, body, 0o644))

	_, err = gen.ValidateAllManifests(root)
	require.ErrorContains(t, err, "duplicate random input content")
	require.ErrorContains(t, err, "lanes/0037.mmd")
	require.ErrorContains(t, err, "lanes/0058.mmd")
}

func TestValidateFamilyManifestRejectsMissingOrRepeatedCaseIDs(t *testing.T) {
	root := t.TempDir()
	require.NoError(t, gen.WriteFamilyAt(root, "tree"))
	count, err := gen.ValidateFamilyManifest(root, "tree")
	require.NoError(t, err)
	require.Equal(t, 2000, count)

	manifest := filepath.Join(root, "corpus", ".cache", "random", "tree.txt")
	raw, err := os.ReadFile(manifest)
	require.NoError(t, err)
	lines := strings.Split(strings.TrimSpace(string(raw)), "\n")

	missing := append([]string{}, lines[:42]...)
	missing = append(missing, lines[43:]...)
	require.NoError(t, os.WriteFile(manifest, []byte(strings.Join(missing, "\n")+"\n"), 0o644))
	_, err = gen.ValidateFamilyManifest(root, "tree")
	require.ErrorContains(t, err, "expected 2000 cases, got 1999")

	repeated := append([]string{}, lines...)
	repeated[1999] = repeated[17]
	require.NoError(t, os.WriteFile(manifest, []byte(strings.Join(repeated, "\n")+"\n"), 0o644))
	_, err = gen.ValidateFamilyManifest(root, "tree")
	require.ErrorContains(t, err, "repeated case path corpus/.cache/random/tree/0017.mmd")

	gapSameCount := append([]string{}, lines...)
	gapSameCount[100] = "corpus/.cache/random/tree/2000.mmd"
	require.NoError(t, os.WriteFile(manifest, []byte(strings.Join(gapSameCount, "\n")+"\n"), 0o644))
	_, err = gen.ValidateFamilyManifest(root, "tree")
	require.ErrorContains(t, err, "missing or out-of-order case ID at index 100")
}

func TestDeliberatelyChangedLeanOutcomeFailsOnlyMatchingShard(t *testing.T) {
	justfileRaw, err := os.ReadFile(filepath.Join("..", "..", "..", "Justfile"))
	require.NoError(t, err)
	script := extractLeanParityOneScript(t, string(justfileRaw))

	tmp := execTempDir(t)
	require.NoError(t, os.MkdirAll(filepath.Join(tmp, "bin"), 0o755))
	require.NoError(t, os.MkdirAll(filepath.Join(tmp, "proofs", ".lake", "build", "bin"), 0o755))
	for _, fam := range []string{"layered", "tree"} {
		dir := filepath.Join(tmp, "corpus", ".cache", "random", fam)
		require.NoError(t, os.MkdirAll(dir, 0o755))
		require.NoError(t, os.WriteFile(filepath.Join(dir, "0000.mmd"), []byte(fam+"\n"), 0o644))
	}

	emdGo := strings.Join([]string{
		"#!/usr/bin/env bash",
		`cmd="${1:-}"`,
		`if [[ "$cmd" == "check" ]]; then exit 0; fi`,
		`last="${@: -1}"`,
		`if [[ "$cmd" == "layout" && "$*" == *"--stage model"* ]]; then printf 'MODEL:%s\n' "$last"; exit 0; fi`,
		`if [[ "$cmd" == "layout" ]]; then printf 'LAYOUT:%s\n' "$last"; exit 0; fi`,
		`if [[ "$cmd" == "render" ]]; then printf 'TEXT:%s\n' "$last"; exit 0; fi`,
		"exit 2",
	}, "\n") + "\n"
	geomcheck := strings.Join([]string{
		"#!/usr/bin/env bash",
		`mode="${1:-}"`,
		`payload="$(cat)"`,
		`path="${payload#MODEL:}"`,
		`if [[ "$mode" == "layout" && "$path" == *"tree/0000.mmd" ]]; then printf 'CHANGED-LEAN:%s\n' "$path"; exit 0; fi`,
		`if [[ "$mode" == "layout" ]]; then printf 'LAYOUT:%s\n' "$path"; exit 0; fi`,
		`if [[ "$mode" == "text" ]]; then printf 'TEXT:%s\n' "$path"; exit 0; fi`,
		"exit 2",
	}, "\n") + "\n"
	require.NoError(t, os.WriteFile(filepath.Join(tmp, "bin", "emd-go"), []byte(emdGo), 0o755))
	require.NoError(t, os.WriteFile(filepath.Join(tmp, "proofs", ".lake", "build", "bin", "geomcheck"), []byte(geomcheck), 0o755))

	outLayered, errLayered := runLeanShardScript(tmp, script, "corpus/.cache/random/layered/0000.mmd")
	require.NoError(t, errLayered, outLayered)

	outTree, errTree := runLeanShardScript(tmp, script, "corpus/.cache/random/tree/0000.mmd")
	require.Error(t, errTree)
	require.Contains(t, outTree, "lean-parity: layout differs")
	require.Contains(t, outTree, "corpus/.cache/random/tree/0000.mmd")
}

func extractLeanParityOneScript(t *testing.T, justfileText string) string {
	t.Helper()
	var lines []string
	inRecipe := false
	for raw := range strings.SplitSeq(justfileText, "\n") {
		if strings.TrimSpace(raw) == "_lean-parity-one FILE:" {
			inRecipe = true
			continue
		}
		if !inRecipe {
			continue
		}
		if raw == "" || (!strings.HasPrefix(raw, " ") && !strings.HasPrefix(raw, "\t")) {
			break
		}
		lines = append(lines, strings.TrimPrefix(raw, "    "))
	}
	script := strings.Join(lines, "\n") + "\n"
	require.Contains(t, script, "geomcheck")
	return script
}

func cleanShellEnv() []string {
	var env []string
	for _, entry := range os.Environ() {
		if strings.HasPrefix(entry, "BASH_ENV=") || strings.HasPrefix(entry, "ENV=") {
			continue
		}
		env = append(env, entry)
	}
	return env
}

func runLeanShardScript(dir, template, file string) (string, error) {
	body := strings.ReplaceAll(template, "{{ quote(FILE) }}", `"`+file+`"`)
	scriptPath := filepath.Join(dir, "run.sh")
	if err := os.WriteFile(scriptPath, []byte(body), 0o700); err != nil {
		return "", err
	}
	cmd := exec.Command("bash", scriptPath)
	cmd.Dir = dir
	cmd.Env = cleanShellEnv()
	var out bytes.Buffer
	cmd.Stdout = &out
	cmd.Stderr = &out
	err := cmd.Run()
	return out.String(), err
}
