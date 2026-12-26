package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
)

var (
	goVersionPattern   = regexp.MustCompile(`(?m)^const Version = "([^"]+)"\s*$`)
	rustVersionPattern = regexp.MustCompile(`(?m)^pub const VERSION: &str = "([^"]+)";\s*$`)
	cargoPkgPattern    = regexp.MustCompile(`(?ms)\[workspace\.package\].*?^version\s*=\s*"([^"]+)"`)
	pnpmWorkflowPin    = regexp.MustCompile(`uses:\s*"pnpm/action-setup@[^"]+"[^\n]*\n\s*with:\s*\n\s*version:\s*"([^"]+)"`)
)

// Options configures a single-version release smoke verification run.
type Options struct {
	RepoRoot    string
	Version     string
	GoBinary    string
	RustBinary  string
	RequireWASM bool
}

func main() {
	var opts Options
	var checkPagesDir string
	flag.StringVar(&opts.RepoRoot, "root", ".", "repository root")
	flag.StringVar(&opts.Version, "version", "", "expected release version (defaults to version.go)")
	flag.StringVar(&opts.GoBinary, "go-bin", filepath.Join("bin", "emd-go"), "path to built Go CLI binary")
	flag.StringVar(&opts.RustBinary, "rs-bin", filepath.Join("bin", "emd-rs"), "path to built Rust CLI binary")
	flag.BoolVar(&opts.RequireWASM, "require-wasm", false, "fail if playground WASM bundles are absent")
	flag.StringVar(&checkPagesDir, "check-pages-dir", "", "verify a built Pages artifact directory and exit")
	flag.Parse()

	if checkPagesDir != "" {
		if err := CheckPagesArtifactWASM(checkPagesDir); err != nil {
			fmt.Fprintf(os.Stderr, "pages-preflight: %v\n", err)
			os.Exit(1)
		}
		fmt.Printf("pages-preflight: verified WASM bundles in %s\n", checkPagesDir)
		return
	}

	if err := RunReleaseSmoke(opts); err != nil {
		fmt.Fprintf(os.Stderr, "release-smoke: %v\n", err)
		os.Exit(1)
	}
	fmt.Printf("release-smoke: verified release candidate %s across source, native, staged launcher, WASM, and advertised commands\n", resolvedVersionOrEmpty(opts))
}

func resolvedVersionOrEmpty(opts Options) string {
	if opts.Version != "" {
		return opts.Version
	}
	v, _ := readRegexVersion(filepath.Join(opts.RepoRoot, "version.go"), goVersionPattern)
	return v
}

func execTempBase() string {
	if info, err := os.Stat("/tmp"); err == nil && info.IsDir() {
		return "/tmp"
	}
	return ""
}

// CheckPagesArtifactWASM verifies that playground/build contains both compiled
// WebAssembly engine bundles before Pages artifact upload or smoke testing.
func CheckPagesArtifactWASM(buildDir string) error {
	required := []string{
		filepath.Join(buildDir, "wasm", "emd-go.wasm"),
		filepath.Join(buildDir, "wasm", "wasm_exec.js"),
		filepath.Join(buildDir, "web", "wasm", "elegant_mermaid_wasm.js"),
		filepath.Join(buildDir, "web", "wasm", "elegant_mermaid_wasm_bg.wasm"),
	}
	for _, path := range required {
		info, err := os.Stat(path)
		if err != nil {
			return fmt.Errorf("missing required Pages WASM asset %s: %w", path, err)
		}
		if info.IsDir() || info.Size() == 0 {
			return fmt.Errorf("empty or directory Pages WASM asset %s", path)
		}
	}
	return nil
}

// RunReleaseSmoke verifies version agreement, pnpm alignment, WASM metadata,
// and every README-advertised CLI command from a staged candidate in a clean directory.
func RunReleaseSmoke(opts Options) error {
	version, err := resolveTargetVersion(opts.RepoRoot, opts.Version)
	if err != nil {
		return err
	}
	if err := VerifySourceVersions(opts.RepoRoot, version); err != nil {
		return err
	}
	if err := VerifyPnpmAlignment(opts.RepoRoot); err != nil {
		return err
	}
	goBin, rsBin, err := resolveBinaries(opts)
	if err != nil {
		return err
	}
	if err := verifyBinaryVersion("emd-go", goBin, version); err != nil {
		return err
	}
	if err := verifyBinaryVersion("emd-rs", rsBin, version); err != nil {
		return err
	}
	if err := VerifyWasmVersions(opts.RepoRoot, version, opts.RequireWASM); err != nil {
		return err
	}
	if err := SmokeInstalledCandidate("go-candidate", goBin, version); err != nil {
		return err
	}
	return SmokeInstalledCandidate("rust-candidate", rsBin, version)
}

func resolveTargetVersion(repoRoot, explicit string) (string, error) {
	if explicit != "" {
		return explicit, nil
	}
	return readRegexVersion(filepath.Join(repoRoot, "version.go"), goVersionPattern)
}

func resolveBinaries(opts Options) (string, string, error) {
	goBin := opts.GoBinary
	if !filepath.IsAbs(goBin) {
		goBin = filepath.Join(opts.RepoRoot, goBin)
	}
	rsBin := opts.RustBinary
	if !filepath.IsAbs(rsBin) {
		rsBin = filepath.Join(opts.RepoRoot, rsBin)
	}
	goAbs, err := filepath.Abs(goBin)
	if err != nil {
		return "", "", err
	}
	rsAbs, err := filepath.Abs(rsBin)
	if err != nil {
		return "", "", err
	}
	return goAbs, rsAbs, nil
}

// VerifySourceVersions ensures version.go, info models, Cargo.toml, and package.json agree.
func VerifySourceVersions(repoRoot, want string) error {
	regexChecks := []struct {
		rel string
		re  *regexp.Regexp
	}{
		{"version.go", goVersionPattern},
		{filepath.Join("internal", "model", "info", "model.go"), goVersionPattern},
		{filepath.Join("crates", "elegant-mermaid", "src", "model", "info.rs"), rustVersionPattern},
		{"Cargo.toml", cargoPkgPattern},
	}
	for _, item := range regexChecks {
		got, err := readRegexVersion(filepath.Join(repoRoot, item.rel), item.re)
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("%s reports version %q, want %q", item.rel, got, want)
		}
	}
	for _, pkgRel := range []string{filepath.Join("web", "package.json"), filepath.Join("playground", "package.json")} {
		got, _, err := readPackageJSONFields(filepath.Join(repoRoot, pkgRel))
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("%s reports version %q, want %q", pkgRel, got, want)
		}
	}
	return nil
}

func readRegexVersion(path string, re *regexp.Regexp) (string, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return "", err
	}
	m := re.FindStringSubmatch(string(raw))
	if m == nil {
		return "", fmt.Errorf("could not parse version in %s", path)
	}
	return m[1], nil
}

func readPackageJSONFields(path string) (string, string, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return "", "", err
	}
	var doc struct {
		Version        string `json:"version"`
		PackageManager string `json:"packageManager"`
	}
	if err := json.Unmarshal(raw, &doc); err != nil {
		return "", "", err
	}
	return doc.Version, doc.PackageManager, nil
}

// VerifyPnpmAlignment checks that all packageManager fields and workflow action-setup pins match.
func VerifyPnpmAlignment(repoRoot string) error {
	pkgPaths := []string{
		filepath.Join("playground", "package.json"),
		filepath.Join("web", "package.json"),
		filepath.Join("tools", "upstream-oracle", "package.json"),
	}
	var canonical string
	for _, rel := range pkgPaths {
		_, pm, err := readPackageJSONFields(filepath.Join(repoRoot, rel))
		if err != nil {
			return err
		}
		version, ok := strings.CutPrefix(pm, "pnpm@")
		if !ok || version == "" {
			return fmt.Errorf("%s has invalid packageManager %q", rel, pm)
		}
		if canonical == "" {
			canonical = version
		} else if version != canonical {
			return fmt.Errorf("%s pins pnpm %q, want %q", rel, version, canonical)
		}
	}
	return verifyWorkflowPnpmPins(repoRoot, canonical)
}

func verifyWorkflowPnpmPins(repoRoot, want string) error {
	workflows := []string{
		filepath.Join(".github", "workflows", "pages.yml"),
		filepath.Join(".github", "workflows", "verify.yml"),
	}
	for _, rel := range workflows {
		raw, err := os.ReadFile(filepath.Join(repoRoot, rel))
		if err != nil {
			return err
		}
		matches := pnpmWorkflowPin.FindAllStringSubmatch(string(raw), -1)
		if len(matches) == 0 {
			return fmt.Errorf("%s has no pnpm/action-setup version pin", rel)
		}
		for _, m := range matches {
			if m[1] != want {
				return fmt.Errorf("%s pins pnpm/action-setup %q, want exact package-manager pin %q", rel, m[1], want)
			}
		}
	}
	return nil
}

func verifyBinaryVersion(label, binPath, wantVersion string) error {
	out, err := exec.Command(binPath, "--version").CombinedOutput()
	if err != nil {
		return fmt.Errorf("%s --version failed: %w (%s)", label, err, strings.TrimSpace(string(out)))
	}
	want := "emd " + wantVersion + "\n"
	if string(out) != want {
		return fmt.Errorf("%s --version printed %q, want %q", label, string(out), want)
	}
	return nil
}

// VerifyWasmVersions checks Go and Rust WASM version responses when built bundles exist.
func VerifyWasmVersions(repoRoot, wantVersion string, requireWASM bool) error {
	goWasm := filepath.Join(repoRoot, "playground", "static", "wasm", "emd-go.wasm")
	rsWasm := filepath.Join(repoRoot, "playground", "static", "web", "wasm", "elegant_mermaid_wasm_bg.wasm")
	_, goErr := os.Stat(goWasm)
	_, rsErr := os.Stat(rsWasm)
	if goErr != nil || rsErr != nil {
		if requireWASM {
			return fmt.Errorf("missing built WASM engines (go=%v, rust=%v)", goErr, rsErr)
		}
		return nil
	}
	script := strings.Join([]string{
		"import { readFileSync } from 'node:fs';",
		"import { join } from 'node:path';",
		"import { pathToFileURL } from 'node:url';",
		"import vm from 'node:vm';",
		"const root = process.argv[1];",
		"const want = `emd ${process.argv[2]}\\n`;",
		"const goDir = join(root, 'playground', 'static', 'wasm');",
		"const rustDir = join(root, 'playground', 'static', 'web', 'wasm');",
		"vm.runInThisContext(readFileSync(join(goDir, 'wasm_exec.js'), 'utf8'), { filename: 'wasm_exec.js' });",
		"const go = new globalThis.Go();",
		"const { instance } = await WebAssembly.instantiate(readFileSync(join(goDir, 'emd-go.wasm')), go.importObject);",
		"go.run(instance);",
		"while (typeof globalThis.emdCall !== 'function') await new Promise((r) => setTimeout(r, 5));",
		"const goRes = JSON.parse(globalThis.emdCall('version', '', '{}'));",
		"if (!goRes.ok || goRes.output !== want) { console.error('go-wasm version mismatch:', goRes); process.exit(1); }",
		"const mod = await import(pathToFileURL(join(rustDir, 'elegant_mermaid_wasm.js')).href);",
		"await mod.default({ module_or_path: readFileSync(join(rustDir, 'elegant_mermaid_wasm_bg.wasm')) });",
		"const rsRes = JSON.parse(mod.emdCall('version', '', '{}'));",
		"if (!rsRes.ok || rsRes.output !== want) { console.error('rust-wasm version mismatch:', rsRes); process.exit(1); }",
		"process.exit(0);",
	}, "\n")
	out, err := exec.Command("node", "--input-type=module", "-e", script, repoRoot, wantVersion).CombinedOutput()
	if err != nil {
		return fmt.Errorf("WASM version verification failed: %w (%s)", err, strings.TrimSpace(string(out)))
	}
	return nil
}

// SmokeInstalledCandidate stages an npm-style emd-cli launcher package in a clean
// temporary directory without publishing and runs every advertised README command.
func SmokeInstalledCandidate(label, binaryPath, wantVersion string) error {
	stageRoot, err := os.MkdirTemp(execTempBase(), "emd-release-smoke-*")
	if err != nil {
		return err
	}
	defer func() { _ = os.RemoveAll(stageRoot) }()

	binDir, workDir, err := stageCandidatePackage(stageRoot, binaryPath, wantVersion)
	if err != nil {
		return fmt.Errorf("%s: %w", label, err)
	}
	env := prependPathEnv(binDir)
	emdExe := filepath.Join(binDir, "emd")
	return runAdvertisedCommands(label, emdExe, workDir, wantVersion, env)
}

func stageCandidatePackage(stageRoot, binaryPath, version string) (string, string, error) {
	pkgDir := filepath.Join(stageRoot, "pkg")
	installBin := filepath.Join(stageRoot, "installed", "node_modules", ".bin")
	workDir := filepath.Join(stageRoot, "workspace")
	for _, dir := range []string{filepath.Join(pkgDir, "bin"), filepath.Join(pkgDir, "vendor"), installBin, workDir} {
		if err := os.MkdirAll(dir, 0o755); err != nil {
			return "", "", err
		}
	}
	rawBin, err := os.ReadFile(binaryPath)
	if err != nil {
		return "", "", err
	}
	if err := os.WriteFile(filepath.Join(pkgDir, "vendor", "emd"), rawBin, 0o755); err != nil {
		return "", "", err
	}
	pkgJSON := fmt.Sprintf("{\n  \"name\": \"emd-cli\",\n  \"version\": %q,\n  \"bin\": { \"emd\": \"bin/emd.js\" }\n}\n", version)
	if err := os.WriteFile(filepath.Join(pkgDir, "package.json"), []byte(pkgJSON), 0o644); err != nil {
		return "", "", err
	}
	launcher := strings.Join([]string{
		"#!/usr/bin/env node",
		"const { spawnSync } = require('node:child_process');",
		"const { join } = require('node:path');",
		"const res = spawnSync(join(__dirname, '..', 'vendor', 'emd'), process.argv.slice(2), { stdio: 'inherit' });",
		"if (res.error) { console.error(res.error.message); process.exit(2); }",
		"process.exit(res.status ?? 2);",
	}, "\n") + "\n"
	launcherPath := filepath.Join(pkgDir, "bin", "emd.js")
	if err := os.WriteFile(launcherPath, []byte(launcher), 0o755); err != nil {
		return "", "", err
	}
	if err := os.Symlink(launcherPath, filepath.Join(installBin, "emd")); err != nil {
		return "", "", err
	}
	return installBin, workDir, nil
}

func prependPathEnv(binDir string) []string {
	var out []string
	replaced := false
	for _, entry := range os.Environ() {
		if strings.HasPrefix(entry, "PATH=") {
			out = append(out, "PATH="+binDir+string(os.PathListSeparator)+strings.TrimPrefix(entry, "PATH="))
			replaced = true
			continue
		}
		out = append(out, entry)
	}
	if !replaced {
		out = append(out, "PATH="+binDir)
	}
	return out
}

func runAdvertisedCommands(label, emdExe, workDir, wantVersion string, env []string) error {
	demo := "flowchart LR\n  A[Write] --> B[Check]\n  B --> C[Render]\n"
	if err := os.WriteFile(filepath.Join(workDir, "demo.mmd"), []byte(demo), 0o644); err != nil {
		return err
	}
	verOut, err := runInCleanDir(workDir, env, emdExe, "--version")
	if err != nil {
		return fmt.Errorf("%s launcher --version: %w", label, err)
	}
	if string(verOut) != "emd "+wantVersion+"\n" {
		return fmt.Errorf("%s launcher --version printed %q, want %q", label, string(verOut), "emd "+wantVersion+"\n")
	}
	if _, err := runInCleanDir(workDir, env, emdExe, "check", "demo.mmd"); err != nil {
		return fmt.Errorf("%s check: %w", label, err)
	}
	if _, err := runInCleanDir(workDir, env, emdExe, "lint", "demo.mmd", "--deny-warnings", "--output-format", "github"); err != nil {
		return fmt.Errorf("%s lint: %w", label, err)
	}
	explainOut, err := runInCleanDir(workDir, env, emdExe, "explain", "flowchart/unclosed-node-bracket")
	if err != nil || len(bytes.TrimSpace(explainOut)) == 0 {
		return fmt.Errorf("%s explain failed or empty: %w", label, err)
	}
	textOut, err := runInCleanDir(workDir, env, emdExe, "render", "demo.mmd", "-e", "text", "--color", "never")
	if err != nil || !bytes.Contains(textOut, []byte("Write")) {
		return fmt.Errorf("%s render text failed: %w", label, err)
	}
	return verifyRenderedArtifacts(label, emdExe, workDir, env)
}

func verifyRenderedArtifacts(label, emdExe, workDir string, env []string) error {
	if _, err := runInCleanDir(workDir, env, emdExe, "render", "demo.mmd", "-e", "png", "-o", "demo.png"); err != nil {
		return fmt.Errorf("%s render png: %w", label, err)
	}
	pngBytes, err := os.ReadFile(filepath.Join(workDir, "demo.png"))
	if err != nil || !bytes.HasPrefix(pngBytes, []byte("\x89PNG\r\n\x1a\n")) {
		return fmt.Errorf("%s render png produced invalid PNG header", label)
	}
	if _, err := runInCleanDir(workDir, env, emdExe, "render", "demo.mmd", "-e", "svg", "--svg-text", "paths", "-o", "demo.svg"); err != nil {
		return fmt.Errorf("%s render svg paths: %w", label, err)
	}
	svgBytes, err := os.ReadFile(filepath.Join(workDir, "demo.svg"))
	if err != nil {
		return err
	}
	if !bytes.Contains(svgBytes, []byte("<svg")) || !bytes.Contains(svgBytes, []byte("<path")) || bytes.Contains(svgBytes, []byte("<text")) {
		return errors.New(label + ": --svg-text paths output must contain <svg and <path outlines without <text elements")
	}
	return nil
}

func runInCleanDir(workDir string, env []string, name string, args ...string) ([]byte, error) {
	cmd := exec.Command(name, args...)
	cmd.Dir = workDir
	cmd.Env = env
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		return nil, fmt.Errorf("%s %s: %w (%s)", name, strings.Join(args, " "), err, strings.TrimSpace(stderr.String()))
	}
	return stdout.Bytes(), nil
}
