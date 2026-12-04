package main

import (
	"bytes"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"testing"
	"unicode"

	"github.com/stretchr/testify/require"
)

var simpleFoldEntry = regexp.MustCompile(`^\('\\u\{([0-9a-f]+)\}', '\\u\{([0-9a-f]+)\}'\),$`)

// The checked-in Rust table must hold exactly this toolchain's
// unicode.SimpleFold step, in the ascending order its binary search needs.
func TestSimpleFoldTableMatchesGoUnicode(t *testing.T) {
	data, err := os.ReadFile(filepath.Join("..", "..", filepath.FromSlash(simpleFoldPath)))
	require.NoError(t, err)
	table := make(map[rune]rune)
	previous := rune(-1)
	for line := range bytes.Lines(data) {
		line = bytes.TrimSpace(line)
		if !bytes.HasPrefix(line, []byte("(")) {
			continue
		}
		match := simpleFoldEntry.FindSubmatch(line)
		require.NotNil(t, match, "malformed entry %q", line)
		from, to := parseScalar(t, match[1]), parseScalar(t, match[2])
		require.Greater(t, from, previous, "entries must ascend at %q", line)
		previous = from
		table[from] = to
	}
	for r := rune(0); r <= unicode.MaxRune; r++ {
		got, found := table[r]
		if !found {
			got = r
		}
		if want := unicode.SimpleFold(r); got != want {
			t.Fatalf("SimpleFold(%U): table gives %U, Go gives %U; run just gen", r, got, want)
		}
	}
}

func parseScalar(t *testing.T, digits []byte) rune {
	t.Helper()
	value, err := strconv.ParseUint(string(digits), 16, 32)
	require.NoError(t, err)
	return rune(value)
}
