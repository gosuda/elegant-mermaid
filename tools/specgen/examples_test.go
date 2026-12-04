package main

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/require"
)

func writeExampleEngine(t *testing.T, root, name, fontOutput string) {
	t.Helper()
	path := filepath.Join(root, "bin", name)
	writeFile(t, path, "#!/bin/sh\nformat=\nsvg_text=\nprevious=\nfor argument do\n  if test \"$previous\" = -e; then format=\"$argument\"; fi\n  if test \"$previous\" = --svg-text; then svg_text=\"$argument\"; fi\n  previous=\"$argument\"\ndone\nif test \"$format\" = text; then printf 'terminal\\n'; elif test \"$svg_text\" = paths; then printf 'path svg\\n'; else printf '"+fontOutput+"\\n'; fi\n")
	require.NoError(t, os.Chmod(path, 0o755))
}

func TestExampleGenerationRejectsEngineDivergence(t *testing.T) {
	root := filepath.Join(t.TempDir())
	writeFile(t, filepath.Join(root, "docs", "examples", "catalog.json"), `[{"slug":"demo","title":"Demo","kind":"flowchart","description":"A test diagram."}]`)
	writeFile(t, filepath.Join(root, "docs", "examples", "demo.mmd"), "flowchart LR\n  A --> B\n")
	writeExampleEngine(t, root, "emd-go", "font svg")
	writeExampleEngine(t, root, "emd-rs", "font svg")

	files, err := addExampleOutputs(root, nil)
	require.NoError(t, err)
	require.Equal(t, []outFile{
		{path: "docs/examples/demo.svg", content: []byte("path svg\n")},
		{path: "docs/examples/demo.txt", content: []byte("terminal\n")},
	}, files)

	writeExampleEngine(t, root, "emd-rs", "different font svg")
	_, err = addExampleOutputs(root, nil)
	require.ErrorContains(t, err, "font-mode SVG output differs")
}
