package main

import (
	"errors"
	"fmt"
	"html"
	"os"
	"path/filepath"
	"slices"
	"strings"
)

const (
	comparisonStartMarker = "<!-- comparison:start -->"
	comparisonEndMarker   = "<!-- comparison:end -->"
)

type comparisonReport struct {
	MermaidPackage   string        `json:"mermaid_package"`
	MermaidVersion   string        `json:"mermaid_version"`
	ChromeVersion    string        `json:"chrome_version"`
	NodeVersion      string        `json:"node_version"`
	HyperfineVersion string        `json:"hyperfine_version"`
	Platform         string        `json:"platform"`
	CPUModel         string        `json:"cpu_model"`
	Kernel           string        `json:"kernel"`
	WarmupRuns       int           `json:"warmup_runs"`
	MeasuredRuns     int           `json:"measured_runs"`
	Examples         []timingEntry `json:"examples"`
}

type timingEntry struct {
	Slug    string         `json:"slug"`
	Emd     rendererTiming `json:"emd"`
	Mermaid rendererTiming `json:"mermaid"`
}

type rendererTiming struct {
	MedianMS      float64 `json:"median_ms"`
	SVGBytes      int     `json:"svg_bytes"`
	Deterministic bool    `json:"deterministic"`
	Command       string  `json:"command"`
}

func replaceComparisonREADME(root string, files []outFile, examples []example) ([]outFile, error) {
	index := slices.IndexFunc(files, func(file outFile) bool { return file.path == "README.md" })
	if index < 0 {
		return files, nil
	}
	text := string(files[index].content)
	head, rest, start := strings.Cut(text, comparisonStartMarker)
	_, tail, end := strings.Cut(rest, comparisonEndMarker)
	if start != end {
		return nil, errors.New("README.md must contain both comparison markers or neither")
	}
	if !start {
		return files, nil
	}
	data, err := os.ReadFile(filepath.Join(root, "docs", "examples", "versus", "measurements.json"))
	if err != nil {
		return nil, err
	}
	var report comparisonReport
	if err := unmarshalStrict(data, &report); err != nil {
		return nil, fmt.Errorf("docs/examples/versus/measurements.json: %w", err)
	}
	block := comparisonMarkdown(report, examples)
	files[index].content = []byte(head + block + tail)
	return files, nil
}

func comparisonMarkdown(report comparisonReport, examples []example) string {
	titles := make(map[string]string, len(examples))
	for _, item := range examples {
		titles[item.Slug] = item.Title
	}
	var b strings.Builder
	b.WriteString(comparisonStartMarker)
	b.WriteString("\n\nEach pair uses one source file. Open either SVG at full size, or use the [live gallery](https://gosuda.github.io/elegant-mermaid/gallery/) for a side-by-side view.\n\n")
	for i, item := range report.Examples {
		if titles[item.Slug] == "" {
			titles[item.Slug] = item.Slug
		}
		title := titles[item.Slug]
		if i != 0 {
			fmt.Fprintf(&b, "<details>\n<summary>%s</summary>\n\n", html.EscapeString(title))
		}
		path := "docs/examples/" + item.Slug
		ref := "docs/examples/versus/" + item.Slug + ".mermaid.svg"
		fmt.Fprintf(&b, "| %s · [Source](%s.mmd) |\n|:---|\n", title, path)
		fmt.Fprintf(&b, "| [elegant-mermaid](%s.svg)<br><br>![%s rendered by elegant-mermaid](%s.svg) |\n", path, title, path)
		fmt.Fprintf(&b, "| [Mermaid CLI %s](%s)<br><br>![%s rendered by Mermaid](%s) |\n\n", report.MermaidVersion, ref, title, ref)
		if i != 0 {
			b.WriteString("</details>\n\n")
		}
	}
	writeMeasurements(&b, report, titles)
	b.WriteString(comparisonEndMarker)
	return b.String()
}

func writeMeasurements(b *strings.Builder, report comparisonReport, titles map[string]string) {
	b.WriteString("<details>\n<summary>Render times, SVG sizes and reproducibility</summary>\n\n")
	fmt.Fprintf(b, "The native `emd` binary and Mermaid CLI %s rendered each source on %s (%s; %s). Mermaid used %s and Node.js %s. Its times include the `npx` launcher and package resolution, not just browser rendering.\n\n", report.MermaidVersion, report.Platform, report.CPUModel, report.Kernel, report.ChromeVersion, report.NodeVersion)
	fmt.Fprintf(b, "Times are the median of %d runs after %d warm-ups with %s on this host. The repeat check compares two SVG files byte for byte. [Full measurements](docs/examples/versus/measurements.json) include the minimum and maximum times.\n", report.MeasuredRuns, report.WarmupRuns, report.HyperfineVersion)
	for _, item := range report.Examples {
		fmt.Fprintf(b, "\n[**%s**](docs/examples/%s.mmd)\n\n", titles[item.Slug], item.Slug)
		writeTiming(b, "emd", item.Emd)
		writeTiming(b, "Mermaid", item.Mermaid)
	}
	b.WriteString("\nRun `just versus` to refresh the [reference SVGs](docs/examples/versus) and measurements. It requires network access, Node.js, Chrome or Chromium, and Hyperfine. `just gen-check` uses the saved measurements and never runs the benchmark.\n")
	if len(report.Examples) > 0 {
		b.WriteString("\nThe timed commands below use `OUTPUT` for the SVG file and `CONFIG` for the temporary browser configuration.\n")
		first := report.Examples[0]
		fmt.Fprintf(b, "\n```sh\nhyperfine --warmup %d --runs %d -- \\\n  '%s'\nhyperfine --warmup %d --runs %d -- \\\n  '%s'\n```\n", report.WarmupRuns, report.MeasuredRuns, first.Emd.Command, report.WarmupRuns, report.MeasuredRuns, first.Mermaid.Command)
	}
	b.WriteString("\n</details>\n\n")
}

func writeTiming(b *strings.Builder, name string, timing rendererTiming) {
	repeat := "files differed"
	if timing.Deterministic {
		repeat = "identical files"
	}
	fmt.Fprintf(b, "- %s: %.3f ms · %d bytes · %s\n", name, timing.MedianMS, timing.SVGBytes, repeat)
}
