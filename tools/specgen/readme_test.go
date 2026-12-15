package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

func nestedReadmeDestination(t *testing.T, content, marker string) string {
	t.Helper()
	_, rest, found := strings.Cut(content, marker)
	require.True(t, found, "missing link %q", marker)
	destination, _, found := strings.Cut(rest, ")")
	require.True(t, found, "unterminated link %q", marker)
	return destination
}

type readmeLink struct{ marker, destination, target string }

func checkReadmeLink(t *testing.T, dir, content string, link readmeLink) {
	t.Helper()
	got := nestedReadmeDestination(t, content, link.marker)
	require.Equal(t, link.destination, got)
	path, _, _ := strings.Cut(got, "#")
	resolved := filepath.Join(dir, filepath.FromSlash(path))
	require.Equal(t, link.target, resolved)
	require.FileExists(t, resolved)
}

func nestedReadmeContent(t *testing.T, path string) string {
	t.Helper()
	data, err := os.ReadFile(path)
	require.NoError(t, err)
	return string(data)
}

func TestNestedCrateReadmesResolveRootDestinations(t *testing.T) {
	root := t.TempDir()
	writeKindsFixture(t, root)
	writeGenerationFixture(t, root)
	writeFile(t, filepath.Join(root, "LICENSE"), "Apache-2.0\n")
	writeFile(t, filepath.Join(root, "docs", "examples", "demo.svg"), "<svg/>\n")
	examples := filepath.Join(root, "docs", "examples")
	writeFile(t, filepath.Join(examples, "catalog.json"), "[]")
	writeFile(t, filepath.Join(examples, "versus", "measurements.json"), `{"examples":[{"slug":"ci-pipeline"}]}`)
	reference := filepath.Join(examples, "versus", "ci-pipeline.mermaid.svg")
	writeFile(t, reference, "<svg/>\n")
	writeFile(t, filepath.Join(examples, "ci-pipeline.svg"), "<svg/>\n")
	writeFile(t, filepath.Join(root, "spec", "topic.md"), "# Topic\n")
	const tildeExample = "~~~~markdown\n[tilde](spec/topic.md)\n~~~~\n"
	const tickExample = "   ````markdown\r\n" +
		"```\r\n[short](spec/topic.md)\r\n" +
		"~~~~\r\n[other](spec/topic.md)\r\n" +
		"```` extra\r\n[text](spec/topic.md)\r\n" +
		"    ````\r\n[indented](spec/topic.md)\r\n" +
		"   ````` \t\r\n"
	const numbered = "1. ~~~markdown\n   [sample](spec/topic.md)\n   ~~~\n"
	const quoted = "> - ````text\n>   [quoted](spec/topic.md)\n"
	const emptyList = "-\n\n ~~~markdown\n[list sample](spec/topic.md)\n ~~~\n"
	const continued = "1.\n   ~~~markdown\n   [list continuation](spec/topic.md)\n    ~~~\n"
	const quoteTab = "> ~~~markdown\n> [quote sample](spec/topic.md)\n>\t~~~\n"
	const unclosed = "~~~markdown\n[unfinished](spec/topic.md)"
	readme := "# Demo\n\n" +
		"![Demo](docs/examples/demo.svg)\n\n" +
		"[Topic](spec/topic.md#part)\n\n" +
		"[License](LICENSE)\n\n" +
		"[Section](#details)\n\n" +
		"[Site](https://example.com/docs)\n\n" +
		"`[sample](spec/topic.md)`\n\n" +
		"```markdown\n[sample](spec/topic.md)\n```\n\n" +
		tildeExample +
		"[After tilde](spec/topic.md)\n\n" +
		tickExample +
		"[After ticks](spec/topic.md#part)\r\n\r\n" +
		"    ~~~~\n[After indentation](spec/topic.md)\n\n" +
		numbered + "\n[After list](spec/topic.md)\n\n" +
		quoted + "\n[After quote](spec/topic.md)\n\n" +
		emptyList + "[After empty list](spec/topic.md)\n\n" +
		continued + "[After continuation](spec/topic.md)\n\n" +
		quoteTab + "> [Still quoted](spec/topic.md)\n\n" +
		"<!-- comparison:start -->\n<!-- comparison:end -->\n\n" +
		"<!-- kinds:start -->\n<!-- kinds:end -->\n" + unclosed
	writeFile(t, filepath.Join(root, "README.md"), readme)
	require.NoError(t, generateRoot(root, discard{}))

	demoTarget := filepath.Join(root, "docs", "examples", "demo.svg")
	topicTarget := filepath.Join(root, "spec", "topic.md")

	for _, dir := range []string{".", "crates/elegant-mermaid", "crates/elegant-mermaid-cli"} {
		t.Run(dir, func(t *testing.T) {
			prefix := "../../"
			if dir == "." {
				prefix = ""
			}
			base := filepath.Join(root, filepath.FromSlash(dir))
			content := nestedReadmeContent(t, filepath.Join(base, "README.md"))
			checkReadmeLink(t, base, content, readmeLink{" rendered by Mermaid](", prefix + "docs/examples/versus/ci-pipeline.mermaid.svg", reference})
			checkReadmeLink(t, base, content, readmeLink{"![Demo](", prefix + "docs/examples/demo.svg", demoTarget})
			checkReadmeLink(t, base, content, readmeLink{"[Topic](", prefix + "spec/topic.md#part", topicTarget})
			checkReadmeLink(t, base, content, readmeLink{"[License](", "LICENSE", filepath.Join(base, "LICENSE")})
			require.Equal(t, "#details", nestedReadmeDestination(t, content, "[Section]("))
			require.Equal(t, "https://example.com/docs", nestedReadmeDestination(t, content, "[Site]("))
			require.Contains(t, content, "`[sample](spec/topic.md)`")
			require.Contains(t, content, "```markdown\n[sample](spec/topic.md)\n```")
			require.NotContains(t, content, "[sample](../../spec/topic.md)")
			require.Contains(t, content, tildeExample)
			require.Contains(t, content, tickExample)
			require.Contains(t, content, unclosed)
			require.Contains(t, content, numbered)
			require.Contains(t, content, quoted)
			require.Contains(t, content, emptyList)
			require.Contains(t, content, continued)
			require.Contains(t, content, quoteTab)
			checkReadmeLink(t, base, content, readmeLink{"[After empty list](", prefix + "spec/topic.md", topicTarget})
			checkReadmeLink(t, base, content, readmeLink{"[After continuation](", prefix + "spec/topic.md", topicTarget})
			checkReadmeLink(t, base, content, readmeLink{"[Still quoted](", prefix + "spec/topic.md", topicTarget})
			checkReadmeLink(t, base, content, readmeLink{"[After list](", prefix + "spec/topic.md", topicTarget})
			checkReadmeLink(t, base, content, readmeLink{"[After quote](", prefix + "spec/topic.md", topicTarget})
			checkReadmeLink(t, base, content, readmeLink{"[After tilde](", prefix + "spec/topic.md", topicTarget})
			checkReadmeLink(t, base, content, readmeLink{"[After ticks](", prefix + "spec/topic.md#part", topicTarget})
			checkReadmeLink(t, base, content, readmeLink{"[After indentation](", prefix + "spec/topic.md", topicTarget})
		})
	}
}
