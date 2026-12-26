package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

func TestSourceVersionsAndPnpmAlignmentMatchRepository(t *testing.T) {
	repoRoot := filepath.Join("..", "..")
	require.NoError(t, VerifySourceVersions(repoRoot, "0.2.0"))
	require.ErrorContains(t, VerifySourceVersions(repoRoot, "9.9.9"), `reports version "0.2.0", want "9.9.9"`)
	require.NoError(t, VerifyPnpmAlignment(repoRoot))
}

func TestPnpmAlignmentRejectsSameMajorWorkflowDrift(t *testing.T) {
	root := t.TempDir()
	writePnpmAlignmentFixture(t, root, "12.18.0")

	err := VerifyPnpmAlignment(root)
	require.ErrorContains(t, err, `pins pnpm/action-setup "12.18.0"`)
	require.ErrorContains(t, err, `want exact package-manager pin "12.23.0"`)

	writePnpmAlignmentFixture(t, root, "12.23.0")
	require.NoError(t, VerifyPnpmAlignment(root))
}

func writePnpmAlignmentFixture(t *testing.T, root, workflowVersion string) {
	t.Helper()
	for _, rel := range []string{
		filepath.Join("playground", "package.json"),
		filepath.Join("web", "package.json"),
		filepath.Join("tools", "upstream-oracle", "package.json"),
	} {
		path := filepath.Join(root, rel)
		require.NoError(t, os.MkdirAll(filepath.Dir(path), 0o755))
		require.NoError(t, os.WriteFile(path, []byte(`{"version":"0.1.0","packageManager":"pnpm@12.23.0"}`+"\n"), 0o644))
	}
	workflow := "uses: \"pnpm/action-setup@73e46992e05b19abd31f2f3c20e0e7370d762115\"\n  with:\n    version: \"" + workflowVersion + "\"\n"
	for _, rel := range []string{
		filepath.Join(".github", "workflows", "pages.yml"),
		filepath.Join(".github", "workflows", "verify.yml"),
	} {
		path := filepath.Join(root, rel)
		require.NoError(t, os.MkdirAll(filepath.Dir(path), 0o755))
		require.NoError(t, os.WriteFile(path, []byte(workflow), 0o644))
	}
}

func TestStaleLauncherOrMissingFormatBlocksReleaseSmoke(t *testing.T) {
	tmp := t.TempDir()
	staleNoLint := writeFakeBinary(t, tmp, "stale-no-lint", strings.Join([]string{
		"#!/bin/sh",
		`if [ "${1:-}" = "--version" ]; then printf 'emd 0.1.0\n'; exit 0; fi`,
		`if [ "${1:-}" = "check" ]; then exit 0; fi`,
		`if [ "${1:-}" = "lint" ]; then echo "unknown command lint" >&2; exit 2; fi`,
		"exit 0",
	}, "\n"))
	err := SmokeInstalledCandidate("stale", staleNoLint, "0.1.0")
	require.ErrorContains(t, err, "unknown command lint")

	staleNoPng := writeFakeBinary(t, tmp, "stale-no-png", strings.Join([]string{
		"#!/bin/sh",
		`if [ "${1:-}" = "--version" ]; then printf 'emd 0.1.0\n'; exit 0; fi`,
		`if [ "${1:-}" = "check" ] || [ "${1:-}" = "lint" ]; then exit 0; fi`,
		`if [ "${1:-}" = "explain" ]; then printf 'flowchart/unclosed-node-bracket\n'; exit 0; fi`,
		`case "$*" in *"-e text"*) printf 'Write -> Check -> Render\n'; exit 0 ;; esac`,
		`case "$*" in *"-e png"*) echo "unsupported format png" >&2; exit 2 ;; esac`,
		"exit 0",
	}, "\n"))
	err = SmokeInstalledCandidate("missing-png", staleNoPng, "0.1.0")
	require.ErrorContains(t, err, "unsupported format png")

	staleNoSvgPaths := writeFakeBinary(t, tmp, "stale-no-paths", strings.Join([]string{
		"#!/bin/sh",
		`if [ "${1:-}" = "--version" ]; then printf 'emd 0.1.0\n'; exit 0; fi`,
		`if [ "${1:-}" = "check" ] || [ "${1:-}" = "lint" ]; then exit 0; fi`,
		`if [ "${1:-}" = "explain" ]; then printf 'flowchart/unclosed-node-bracket\n'; exit 0; fi`,
		`case "$*" in *"-e text"*) printf 'Write -> Check -> Render\n'; exit 0 ;; esac`,
		`case "$*" in *"-e png"*) printf '\211PNG\r\n\032\nbody' > demo.png; exit 0 ;; esac`,
		`case "$*" in *"--svg-text paths"*) printf '<svg><text>Write</text></svg>' > demo.svg; exit 0 ;; esac`,
		"exit 0",
	}, "\n"))
	err = SmokeInstalledCandidate("font-svg-instead-of-paths", staleNoSvgPaths, "0.1.0")
	require.ErrorContains(t, err, "without <text elements")
}

func TestCheckPagesArtifactWASMStopsWhenBundleMissing(t *testing.T) {
	buildDir := t.TempDir()
	require.NoError(t, os.MkdirAll(filepath.Join(buildDir, "wasm"), 0o755))
	require.NoError(t, os.MkdirAll(filepath.Join(buildDir, "web", "wasm"), 0o755))
	require.NoError(t, os.WriteFile(filepath.Join(buildDir, "wasm", "wasm_exec.js"), []byte("ok"), 0o644))
	require.NoError(t, os.WriteFile(filepath.Join(buildDir, "web", "wasm", "elegant_mermaid_wasm.js"), []byte("ok"), 0o644))
	require.NoError(t, os.WriteFile(filepath.Join(buildDir, "web", "wasm", "elegant_mermaid_wasm_bg.wasm"), []byte("wasm"), 0o644))

	err := CheckPagesArtifactWASM(buildDir)
	require.ErrorContains(t, err, "missing required Pages WASM asset")
	require.ErrorContains(t, err, "emd-go.wasm")

	require.NoError(t, os.WriteFile(filepath.Join(buildDir, "wasm", "emd-go.wasm"), []byte("wasm"), 0o644))
	require.NoError(t, CheckPagesArtifactWASM(buildDir))
}

func writeFakeBinary(t *testing.T, dir, name, content string) string {
	t.Helper()
	p := filepath.Join(dir, name)
	require.NoError(t, os.WriteFile(p, []byte(content+"\n"), 0o755))
	return p
}
