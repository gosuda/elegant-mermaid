package main

import (
	"bytes"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
)

const (
	examplesStartMarker = "<!-- examples:start -->"
	examplesEndMarker   = "<!-- examples:end -->"
)

var exampleSlugPattern = regexp.MustCompile(`^[a-z0-9]+(?:-[a-z0-9]+)*$`)

type example struct {
	Slug        string `json:"slug"`
	Title       string `json:"title"`
	Kind        string `json:"kind"`
	Description string `json:"description"`
}

func addExampleOutputs(root string, files []outFile) ([]outFile, error) {
	catalogPath := filepath.Join(root, "docs", "examples", "catalog.json")
	data, err := os.ReadFile(catalogPath)
	if errors.Is(err, os.ErrNotExist) {
		return files, nil
	}
	if err != nil {
		return nil, err
	}
	var examples []example
	if err := unmarshalStrict(data, &examples); err != nil {
		return nil, fmt.Errorf("docs/examples/catalog.json: %w", err)
	}
	seen := make(map[string]struct{}, len(examples))
	rendered := make(map[string][2][]byte, len(examples))
	for _, item := range examples {
		var err error
		files, err = renderCatalogExample(root, item, seen, files, rendered)
		if err != nil {
			return nil, err
		}
	}
	files, err = replaceExamplesREADME(root, files, examples, rendered)
	if err != nil {
		return nil, err
	}
	return replaceComparisonREADME(root, files, examples)
}

func renderCatalogExample(root string, item example, seen map[string]struct{}, files []outFile, rendered map[string][2][]byte) ([]outFile, error) {
	if err := checkCatalogExample(item, seen); err != nil {
		return nil, err
	}
	source := "docs/examples/" + item.Slug + ".mmd"
	svg, err := renderExample(root, "bin/emd-go", source, "svg", "paths")
	if err != nil {
		return nil, err
	}
	text, err := renderCatalogText(root, source)
	if err != nil {
		return nil, err
	}
	if err := checkCatalogFontParity(root, source); err != nil {
		return nil, err
	}
	files = append(files,
		outFile{path: "docs/examples/" + item.Slug + ".svg", content: svg},
		outFile{path: "docs/examples/" + item.Slug + ".txt", content: text},
	)
	rendered[item.Slug] = [2][]byte{svg, text}
	return files, nil
}

func checkCatalogExample(item example, seen map[string]struct{}) error {
	if !exampleSlugPattern.MatchString(item.Slug) || item.Title == "" || item.Kind == "" || item.Description == "" {
		return fmt.Errorf("docs/examples/catalog.json: invalid entry %q", item.Slug)
	}
	if _, exists := seen[item.Slug]; exists {
		return fmt.Errorf("docs/examples/catalog.json: duplicate slug %q", item.Slug)
	}
	seen[item.Slug] = struct{}{}
	return nil
}

func renderCatalogText(root, source string) ([]byte, error) {
	text, err := renderExample(root, "bin/emd-go", source, "text", "")
	if err != nil {
		return nil, err
	}
	rustText, err := renderExample(root, "bin/emd-rs", source, "text", "")
	if err != nil {
		return nil, err
	}
	if !bytes.Equal(text, rustText) {
		return nil, fmt.Errorf("%s: Go and Rust text output differs", source)
	}
	return text, nil
}

func checkCatalogFontParity(root, source string) error {
	goFontSVG, err := renderExample(root, "bin/emd-go", source, "svg", "font")
	if err != nil {
		return err
	}
	rustFontSVG, err := renderExample(root, "bin/emd-rs", source, "svg", "font")
	if err != nil {
		return err
	}
	if !bytes.Equal(goFontSVG, rustFontSVG) {
		return fmt.Errorf("%s: Go and Rust font-mode SVG output differs", source)
	}
	return nil
}

func renderExample(root, engine, source, format, svgText string) ([]byte, error) {
	args := []string{"render", "-e", format, "-t", "elegant-light"}
	if format == "svg" {
		args = append(args, "--svg-text", svgText)
	} else {
		args = append(args, "--charset", "unicode", "--color", "never")
	}
	args = append(args, source)
	cmd := exec.Command(filepath.Join(root, filepath.FromSlash(engine)), args...)
	cmd.Dir = root
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		return nil, fmt.Errorf("%s %s: %w: %s", engine, source, err, bytes.TrimSpace(stderr.Bytes()))
	}
	return stdout.Bytes(), nil
}

func replaceExamplesREADME(root string, files []outFile, examples []example, rendered map[string][2][]byte) ([]outFile, error) {
	index := slices.IndexFunc(files, func(file outFile) bool { return file.path == "README.md" })
	if index < 0 {
		return files, nil
	}
	text := string(files[index].content)
	_, rest, start := strings.Cut(text, examplesStartMarker)
	_, _, end := strings.Cut(rest, examplesEndMarker)
	if start != end {
		return nil, errors.New("README.md must contain both examples markers or neither")
	}
	if !start {
		return files, nil
	}
	block, err := examplesMarkdown(root, examples, rendered)
	if err != nil {
		return nil, err
	}
	return files, replaceREADMESections(files, examplesStartMarker, examplesEndMarker, block)
}

func examplesMarkdown(root string, examples []example, rendered map[string][2][]byte) (string, error) {
	var b strings.Builder
	b.WriteString(examplesStartMarker)
	b.WriteString("\n\nEach example shows its SVG image. The Mermaid source and the terminal text sit inside collapsible blocks. Open the [live gallery](https://gosuda.github.io/elegant-mermaid/gallery/) to compare every example with the official Mermaid CLI, or change a diagram in the [playground](https://gosuda.github.io/elegant-mermaid/).\n")
	for _, item := range examples {
		source, err := os.ReadFile(filepath.Join(root, "docs", "examples", item.Slug+".mmd"))
		if err != nil {
			return "", err
		}
		output := rendered[item.Slug]
		fmt.Fprintf(&b, "\n### %s\n\n%s\n\n![%s](docs/examples/%s.svg)\n\n", item.Title, item.Description, item.Title, item.Slug)
		b.WriteString("<details>\n<summary>Mermaid source</summary>\n\n```mermaid\n")
		b.Write(bytes.TrimSuffix(source, []byte("\n")))
		b.WriteString("\n```\n\n</details>\n\n<details>\n<summary>Terminal output</summary>\n\n```text\n")
		b.Write(bytes.TrimPrefix(output[1], []byte("\n")))
		b.WriteString("```\n\n</details>\n")
	}
	b.WriteString("\n")
	b.WriteString(examplesEndMarker)
	return b.String(), nil
}

func replaceREADMESections(files []outFile, startMarker, endMarker, block string) error {
	for index := range files {
		path := files[index].path
		if path != "README.md" && path != "crates/elegant-mermaid/README.md" && path != "crates/elegant-mermaid-cli/README.md" {
			continue
		}
		head, rest, start := strings.Cut(string(files[index].content), startMarker)
		_, tail, end := strings.Cut(rest, endMarker)
		if start != end {
			return fmt.Errorf("%s must contain both section markers or neither", path)
		}
		if start {
			files[index].content = []byte(head + block + tail)
		}
	}
	return nil
}
