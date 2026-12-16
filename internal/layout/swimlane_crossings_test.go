package layout

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/stretchr/testify/require"
)

func TestSwimlaneReturnLeavesTheDecisionWithoutCrossingTheForwardPath(t *testing.T) {
	for _, file := range []string{
		"swimlanes~0006.mmd",
		"swimlanes~0011.mmd",
		"swimlanes~pr-check~query-process.mmd",
		"swimlanes~pr-check~8-query-process-2.mmd",
	} {
		t.Run(file, func(t *testing.T) {
			source, err := os.ReadFile(filepath.Join("..", "..", "corpus", "swimlane", "mermaid", file))
			require.NoError(t, err)
			s := swimlaneScene(t, string(source), scene.ProfileVector)
			metrics, err := scene.MeasureMetrics(&s.Dump, 0)
			require.NoError(t, err)
			require.True(t, metrics.HardOK)
			require.Zero(t, metrics.Crossings, "the two arms have disjoint routes across three bands")
		})
	}
}
