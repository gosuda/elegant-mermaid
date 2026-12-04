package lint

import (
	"strings"

	"github.com/gosuda/elegant-mermaid/internal/diag"
)

func preferFlowchart(b *Block, row Row) []diag.Diagnostic {
	if b.Token != "graph" {
		return nil
	}
	return []diag.Diagnostic{diagnostic(row, row.Summary, b.Header)}
}

func requireDirection(b *Block, row Row) []diag.Diagnostic {
	at := skipBlanks(b.Source, b.Header.End, len(b.Source))
	if at < len(b.Source) && !strings.ContainsRune("\r\n;", rune(b.Source[at])) {
		return nil
	}
	return []diag.Diagnostic{diagnostic(row, row.Summary, b.Header)}
}
