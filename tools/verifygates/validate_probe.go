package main

import (
	"bytes"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
)

type probeCase struct {
	name          string
	checkExit     int
	layoutExit    int
	validatorExit int
	verdict       string
	failEngine    string
	failProfile   string
	wantExit      int
	wantStderr    []string
}

func main() {
	if err := VerifyJustfileValidateRecipe("."); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	fmt.Println("validate-probe: all geometry pipeline exit-status cases verified")
}

// VerifyJustfileValidateRecipe extracts _validate-one from Justfile and checks
// all required pipeline exit-status combinations against temporary stand-ins.
func VerifyJustfileValidateRecipe(repoRoot string) error {
	raw, err := os.ReadFile(filepath.Join(repoRoot, "Justfile"))
	if err != nil {
		return err
	}
	body, err := ExtractValidateRecipe(string(raw), "fixture.mmd")
	if err != nil {
		return err
	}
	return RunValidateProbeSuite(body)
}

// ExtractValidateRecipe extracts the `_validate-one FILE:` shell script body
// from a Justfile and substitutes `{{ quote(FILE) }}` with fixturePath.
func ExtractValidateRecipe(justfileText, fixturePath string) (string, error) {
	var body []string
	inRecipe := false
	for raw := range strings.SplitSeq(justfileText, "\n") {
		if strings.TrimSpace(raw) == "_validate-one FILE:" {
			inRecipe = true
			continue
		}
		if !inRecipe {
			continue
		}
		if raw == "" || (!strings.HasPrefix(raw, " ") && !strings.HasPrefix(raw, "\t")) {
			break
		}
		trimmed := strings.TrimPrefix(raw, "    ")
		trimmed = strings.ReplaceAll(trimmed, "{{ quote(FILE) }}", strconv.Quote(fixturePath))
		body = append(body, trimmed)
	}
	script := strings.Join(body, "\n") + "\n"
	if !strings.Contains(script, "geomcheck validate") {
		return "", errors.New("_validate-one recipe body missing geomcheck validate")
	}
	return script, nil
}

func execTempBase() string {
	if info, err := os.Stat("/tmp"); err == nil && info.IsDir() {
		return "/tmp"
	}
	return ""
}

// RunValidateProbeSuite executes the extracted script across all required
// check, layout, and validator exit-status combinations.
func RunValidateProbeSuite(scriptBody string) error {
	tmp, err := os.MkdirTemp(execTempBase(), "emd-validate-probe-*")
	if err != nil {
		return err
	}
	defer func() { _ = os.RemoveAll(tmp) }()
	if err := writeStandInBinaries(tmp, scriptBody); err != nil {
		return err
	}
	for _, tc := range requiredProbeCases() {
		if err := runSingleProbeCase(tmp, tc); err != nil {
			return err
		}
	}
	return nil
}

func writeStandInBinaries(dir, scriptBody string) error {
	if err := os.MkdirAll(filepath.Join(dir, "bin"), 0o755); err != nil {
		return err
	}
	if err := os.MkdirAll(filepath.Join(dir, "proofs", ".lake", "build", "bin"), 0o755); err != nil {
		return err
	}
	if err := os.WriteFile(filepath.Join(dir, "check.sh"), []byte(scriptBody), 0o700); err != nil {
		return err
	}
	engineScript := func(engineName string) string {
		return strings.Join([]string{
			"#!/usr/bin/env bash",
			`if [[ "${1:-}" == "check" ]]; then exit "${CHECK}"; fi`,
			`profile="${3:-}"`,
			fmt.Sprintf(`if [[ -n "${FAIL_ENGINE:-}" && "${FAIL_ENGINE}" != %q ]]; then printf '{}\n'; exit 0; fi`, engineName),
			`if [[ -n "${FAIL_PROFILE:-}" && "${FAIL_PROFILE}" != "$profile" ]]; then printf '{}\n'; exit 0; fi`,
			`printf '{}\n'`,
			`exit "${LAYOUT}"`,
		}, "\n") + "\n"
	}
	if err := os.WriteFile(filepath.Join(dir, "bin", "emd-go"), []byte(engineScript("bin/emd-go")), 0o755); err != nil {
		return err
	}
	if err := os.WriteFile(filepath.Join(dir, "bin", "emd-rs"), []byte(engineScript("bin/emd-rs")), 0o755); err != nil {
		return err
	}
	validator := strings.Join([]string{
		"#!/usr/bin/env bash",
		"cat >/dev/null",
		`printf '%s\n' "${VERDICT}"`,
		`exit "${VALIDATOR}"`,
	}, "\n") + "\n"
	return os.WriteFile(filepath.Join(dir, "proofs", ".lake", "build", "bin", "geomcheck"), []byte(validator), 0o755)
}

func requiredProbeCases() []probeCase {
	return []probeCase{
		{name: "valid-control", checkExit: 0, layoutExit: 0, validatorExit: 0, verdict: "valid", wantExit: 0},
		{
			name: "layout-exit-2-valid-word", checkExit: 0, layoutExit: 2, validatorExit: 0, verdict: "valid",
			wantExit: 1, wantStderr: []string{"bin/emd-go", "vector", "fixture.mmd"},
		},
		{
			name: "validator-exit-2-valid-word", checkExit: 0, layoutExit: 0, validatorExit: 2, verdict: "valid",
			wantExit: 1, wantStderr: []string{"bin/emd-go", "vector", "fixture.mmd"},
		},
		{
			name: "rust-cell-layout-exit-2", checkExit: 0, layoutExit: 2, validatorExit: 0, verdict: "valid",
			failEngine: "bin/emd-rs", failProfile: "cell",
			wantExit: 1, wantStderr: []string{"bin/emd-rs", "cell", "fixture.mmd"},
		},
		{
			name: "invalid-verdict-exit-0", checkExit: 0, layoutExit: 0, validatorExit: 0, verdict: "invalid layout-01: overlap",
			wantExit: 1, wantStderr: []string{"bin/emd-go", "vector", "fixture.mmd", "invalid layout-01"},
		},
		{name: "rejected-diagram-skipped", checkExit: 1, layoutExit: 2, validatorExit: 2, verdict: "invalid", wantExit: 0},
		{name: "check-crash-exit-2", checkExit: 2, layoutExit: 0, validatorExit: 0, verdict: "valid", wantExit: 1},
	}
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

func runSingleProbeCase(dir string, tc probeCase) error {
	cmd := exec.Command("bash", filepath.Join(dir, "check.sh"))
	cmd.Dir = dir
	cmd.Env = append(cleanShellEnv(),
		"CHECK="+strconv.Itoa(tc.checkExit),
		"LAYOUT="+strconv.Itoa(tc.layoutExit),
		"VALIDATOR="+strconv.Itoa(tc.validatorExit),
		"VERDICT="+tc.verdict,
		"FAIL_ENGINE="+tc.failEngine,
		"FAIL_PROFILE="+tc.failProfile,
	)
	var out bytes.Buffer
	cmd.Stdout = &out
	cmd.Stderr = &out
	err := cmd.Run()
	gotExit := exitCodeOf(err)
	if gotExit != tc.wantExit {
		return fmt.Errorf("case %s: got exit %d, want %d (output: %s)", tc.name, gotExit, tc.wantExit, strings.TrimSpace(out.String()))
	}
	return checkRequiredSubstrings(tc.name, out.String(), tc.wantStderr)
}

func exitCodeOf(err error) int {
	if err == nil {
		return 0
	}
	var exitErr *exec.ExitError
	if errors.As(err, &exitErr) {
		return exitErr.ExitCode()
	}
	return -1
}

func checkRequiredSubstrings(caseName, output string, substrings []string) error {
	for _, needle := range substrings {
		if !strings.Contains(output, needle) {
			return fmt.Errorf("case %s: diagnostic output %q missing %q", caseName, strings.TrimSpace(output), needle)
		}
	}
	return nil
}
