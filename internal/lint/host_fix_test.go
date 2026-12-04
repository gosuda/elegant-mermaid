package lint

import (
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	"github.com/gosuda/elegant-mermaid/internal/markdown"
	"github.com/gosuda/elegant-mermaid/internal/source"
)

func TestApplyHostFixesRemovesWholeLines(t *testing.T) {
	cases := []struct{ name, host, want string }{
		{
			name: "last line of a top-level fence",
			host: "# T\n\n```mermaid\nflowchart TD\n  A --> B\n  end\n```\n\nafter\n",
			want: "# T\n\n```mermaid\nflowchart TD\n  A --> B\n```\n\nafter\n",
		},
		{
			name: "last line inside a block quote",
			host: "> ```mermaid\n> flowchart TD\n>   A --> B\n>   end\n> ```\n",
			want: "> ```mermaid\n> flowchart TD\n>   A --> B\n> ```\n",
		},
		{
			name: "last line inside a list item",
			host: "- item\n\n  ```mermaid\n  flowchart TD\n    A --> B\n    end\n  ```\n",
			want: "- item\n\n  ```mermaid\n  flowchart TD\n    A --> B\n  ```\n",
		},
		{
			name: "last line with CRLF endings",
			host: "```mermaid\r\nflowchart TD\r\n  A --> B\r\n  end\r\n```\r\n",
			want: "```mermaid\r\nflowchart TD\r\n  A --> B\r\n```\r\n",
		},
		{
			name: "last line of an unclosed fence",
			host: "```mermaid\nflowchart TD\n  A --> B\n  end\n",
			want: "```mermaid\nflowchart TD\n  A --> B\n",
		},
		{
			name: "middle line of a top-level fence",
			host: "```mermaid\nflowchart TD\n  end\n  A --> B\n```\n",
			want: "```mermaid\nflowchart TD\n  A --> B\n```\n",
		},
		{
			name: "middle line inside a block quote",
			host: "> ```mermaid\n> flowchart TD\n>   end\n>   A --> B\n> ```\n",
			want: "> ```mermaid\n> flowchart TD\n>   A --> B\n> ```\n",
		},
		{
			name: "first and last lines in one pass",
			host: "```mermaid\nflowchart TD\n  end\n  A --> B\n  end\n```\n",
			want: "```mermaid\nflowchart TD\n  A --> B\n```\n",
		},
		{
			name: "a blank line before the closing fence stays",
			host: "```mermaid\nflowchart TD\n  A --> B\n  end\n\n```\n",
			want: "```mermaid\nflowchart TD\n  A --> B\n\n```\n",
		},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			out, applied := ApplyHostFixes([]byte(c.host), Config{}, diag.FixUnsafe)
			require.Equal(t, c.want, string(out))
			require.Positive(t, applied)
			again, more := ApplyHostFixes(out, Config{}, diag.FixUnsafe)
			require.Equal(t, c.want, string(again))
			require.Zero(t, more)
		})
	}
}

func TestHostFixEditsStayOnHostLines(t *testing.T) {
	host := []byte("> ```mermaid\n> flowchart TD\n>   A --> B\n>   end\n> ```\n")
	var edits []diag.Edit
	for _, d := range LintHost(host, Config{}).Diagnostics {
		for _, f := range d.Fixes {
			edits = append(edits, f.Edits...)
		}
	}
	require.Len(t, edits, 1)
	start, end := edits[0].Span.Start, edits[0].Span.End
	require.Equal(t, ">   end\n", string(host[start:end]))
	require.Empty(t, edits[0].NewText)
}

func TestApplyHostFixesKeepsInLineEditsInTheirBlock(t *testing.T) {
	host := "> ```mermaid\n> flowchart LR\n>   A -> B\n> ```\n"
	out, applied := ApplyHostFixes([]byte(host), Config{}, diag.FixSafe)
	require.Equal(t, "> ```mermaid\n> flowchart LR\n>   A --> B\n> ```\n", string(out))
	require.Equal(t, 1, applied)
}

func TestApplyHostFixesKeepsInsertedLinesInTheirContainers(t *testing.T) {
	cases := []struct{ name, host, want string }{
		{
			name: "block quote",
			host: "> ```mermaid\n> flowchart LR\n>   A --> B %% note\n> ```\n\nafter\n",
			want: "> ```mermaid\n> flowchart LR\n>   %% note\n>   A --> B\n> ```\n\nafter\n",
		},
		{
			name: "list item",
			host: "- item\n\n  ```mermaid\n  flowchart LR\n    A --> B %% note\n  ```\n",
			want: "- item\n\n  ```mermaid\n  flowchart LR\n    %% note\n    A --> B\n  ```\n",
		},
		{
			name: "block quote in a list item with CRLF endings",
			host: "- item\r\n\r\n  > ```mermaid\r\n  > flowchart LR\r\n  >   A --> B %% note\r\n  > ```\r\n",
			want: "- item\r\n\r\n  > ```mermaid\r\n  > flowchart LR\r\n  >   %% note\r\n  >   A --> B\r\n  > ```\r\n",
		},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			out, applied := ApplyHostFixes([]byte(c.host), Config{}, diag.FixSafe)
			require.Equal(t, c.want, string(out))
			require.Positive(t, applied)
		})
	}
}

func TestHostEditsReproduceTheBlockEdit(t *testing.T) {
	hosts := map[string]string{
		"top-level fence":       "```mermaid\nflowchart LR\n  A --> B\n```\n\nafter\n",
		"block quote":           "> ```mermaid\n> flowchart LR\n>   A --> B\n> ```\n\nafter\n",
		"list item":             "- item\n\n  ```mermaid\n  flowchart LR\n    A --> B\n  ```\n\nafter\n",
		"block quote in a list": "- item\n\n  > ```mermaid\n  > flowchart LR\n  >   A --> B\n  > ```\n\nafter\n",
		"CRLF block quote":      "> ```mermaid\r\n> flowchart LR\r\n>   A --> B\r\n> ```\r\n\r\nafter\r\n",
	}
	for name, host := range hosts {
		blocks := markdown.Blocks([]byte(host))
		require.Len(t, blocks, 1, name)
		b := blocks[0]
		nl := "\n"
		if strings.Contains(host, "\r\n") {
			nl = "\r\n"
		}
		line := strings.Index(string(b.Source), "  A --> B")
		end := line + len("  A --> B")
		edits := map[string]diag.Edit{
			"lines before a line":        {Span: source.Span{Start: line, End: line}, NewText: "  %% x" + nl + "  %% y" + nl},
			"a line after a line":        {Span: source.Span{Start: end, End: end}, NewText: nl + "  %% x"},
			"lines after the last break": {Span: source.Span{Start: len(b.Source), End: len(b.Source)}, NewText: "  %% x" + nl + "  %% y" + nl},
			"a token split over lines":   {Span: source.Span{Start: end - 1, End: end}, NewText: "B" + nl + "  B --> C"},
			"the last line replaced":     {Span: source.Span{Start: line, End: len(b.Source)}, NewText: "  A --> C" + nl + "  C --> B" + nl},
		}
		for label, e := range edits {
			want := splice(b.Source, []edit{{start: e.Span.Start, end: e.Span.End, text: e.NewText}})
			mapped := hostEdit([]byte(host), b, e)
			fixed := splice([]byte(host), []edit{{start: mapped.Span.Start, end: mapped.Span.End, text: mapped.NewText}})
			got := markdown.Blocks(fixed)
			require.Len(t, got, 1, "%s: %s", name, label)
			require.Equal(t, string(want), string(got[0].Source), "%s: %s", name, label)
			require.True(t, strings.HasSuffix(string(fixed), nl+"after"+nl), "%s: %s", name, label)
		}
	}
}
