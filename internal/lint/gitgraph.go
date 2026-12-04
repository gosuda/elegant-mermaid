package lint

import (
	"slices"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	model "github.com/gosuda/elegant-mermaid/internal/model/gitgraph"
	"github.com/gosuda/elegant-mermaid/internal/source"
)

func gitgraphDuplicateTag(m *model.Model, row Row) []diag.Diagnostic {
	seen := make(map[string]int)
	var out []diag.Diagnostic
	for i, c := range m.CommitHistory {
		for _, tag := range c.Tags {
			if prior, ok := seen[tag]; ok && prior != i {
				out = append(out, diagnostic(row, row.Summary, c.Span))
			}
			seen[tag] = i
		}
	}
	return out
}

func gitgraphNoCommits(m *model.Model, row Row) []diag.Diagnostic {
	if len(m.Commits) == 0 {
		return []diag.Diagnostic{diagnostic(row, row.Summary, source.Span{})}
	}
	return nil
}

func gitgraphCheckoutBeforeBranch(b *Block, m *model.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, d := range b.Syntax {
		if (d.Code != "gitgraph/unknown-branch" && d.Code != "gitgraph/merge-unknown-branch") || d.Span.End > len(b.Source) {
			continue
		}
		name := unquoteBranch(string(b.Source[d.Span.Start:d.Span.End]))
		later := slices.IndexFunc(m.Branches, func(br model.Branch) bool { return br.Name == name && br.Span.Start > d.Span.Start })
		if later < 0 {
			continue
		}
		found := diagnostic(row, "branch "+name+" is used before its branch line", d.Span)
		found.Related = []diag.Related{{Span: m.Branches[later].Span, Message: "branch created here"}}
		out = append(out, found)
	}
	return out
}

func unquoteBranch(text string) string {
	if len(text) >= 2 && (text[0] == '"' || text[0] == '\'') && text[len(text)-1] == text[0] {
		return text[1 : len(text)-1]
	}
	return text
}

var gitgraphRuleNames = []string{"duplicate-tag", "no-commits", "checkout-before-branch"}

func gitgraphRuleDiagnostics(a *Analysis, row Row) []diag.Diagnostic {
	a.parseKind()
	switch row.Code {
	case "gitgraph/checkout-before-branch":
		return gitgraphCheckoutBeforeBranch(&a.Block, a.gitgraphModel, row)
	case "gitgraph/duplicate-tag":
		return gitgraphDuplicateTag(a.gitgraphModel, row)
	case "gitgraph/no-commits":
		return gitgraphNoCommits(a.gitgraphModel, row)
	}
	return nil
}
