package main

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

func TestJustfileValidateOnePipelineExitStatus(t *testing.T) {
	repoRoot := filepath.Join("..", "..")
	require.NoError(t, VerifyJustfileValidateRecipe(repoRoot))
}

func TestValidateProbeCatchesDiscardedAssignmentExitStatus(t *testing.T) {
	buggyJustfile := strings.Join([]string{
		"_validate-one FILE:",
		"    #!/usr/bin/env bash",
		"    set -uo pipefail",
		"    f={{ quote(FILE) }}",
		`    bin/emd-go check --output-format json "$f" >/dev/null 2>&1; status=$?`,
		`    case "$status" in 0) ;; 1) exit 0 ;; *) echo "validate: check failed with exit $status: $f"; exit 1 ;; esac`,
		"    for engine in bin/emd-go bin/emd-rs; do",
		"      for profile in vector cell; do",
		`        verdict="$("$engine" layout --profile "$profile" "$f" 2>/dev/null | proofs/.lake/build/bin/geomcheck validate 2>&1)"`,
		`        test "$verdict" = "valid" && continue`,
		`        echo "validate: $engine $profile $f: $verdict"`,
		"        exit 1",
		"      done",
		"    done",
		"",
	}, "\n")

	script, err := ExtractValidateRecipe(buggyJustfile, "fixture.mmd")
	require.NoError(t, err)
	err = RunValidateProbeSuite(script)
	require.ErrorContains(t, err, "layout-exit-2-valid-word: got exit 0, want 1")
}
