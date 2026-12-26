package mermaid_test

import (
	"context"
	"testing"

	mermaid "github.com/gosuda/elegant-mermaid"
	"github.com/stretchr/testify/require"
)

func TestLayoutWithDiagnosticsReportsMissingIconAndClearsWithPack(t *testing.T) {
	const src = "flowchart LR\n  A@{ icon: 'x:none', label: 'Gone' } --> B[Plain]\n"
	doc := mermaid.Parse([]byte(src))
	require.False(t, doc.HasErrors())

	sceneNoPack, ds, err := mermaid.LayoutWithDiagnostics(t.Context(), doc, mermaid.LayoutOptions{})
	require.NoError(t, err)
	require.Len(t, ds, 1)
	require.Equal(t, "icon/pack-missing", ds[0].Code)
	require.Equal(t, mermaid.SeverityInfo, ds[0].Severity)
	require.Equal(t, "icon x:none is not available", ds[0].Message)
	require.Equal(t, mermaid.Span{Start: 15, End: 49}, ds[0].Span)

	legacyScene, err := mermaid.Layout(t.Context(), doc, mermaid.LayoutOptions{})
	require.NoError(t, err)
	require.Equal(t, legacyScene.Dump(), sceneNoPack.Dump())

	pack, err := mermaid.ParseIconPack([]byte(`{"prefix":"x","width":24,"height":24,"icons":{"none":{"body":"<path d=\"M0 0h24v24H0z\"/>"}}}`))
	require.NoError(t, err)

	_, dsWithPack, err := mermaid.LayoutWithDiagnostics(t.Context(), doc, mermaid.LayoutOptions{
		IconPacks: []*mermaid.IconPack{pack},
	})
	require.NoError(t, err)
	require.Empty(t, dsWithPack)

	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	_, _, err = mermaid.LayoutWithDiagnostics(ctx, doc, mermaid.LayoutOptions{})
	require.ErrorIs(t, err, context.Canceled)
}
