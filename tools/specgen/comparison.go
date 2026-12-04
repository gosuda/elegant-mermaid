package main

import (
	"errors"
	"fmt"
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
	_, rest, start := strings.Cut(text, comparisonStartMarker)
	_, _, end := strings.Cut(rest, comparisonEndMarker)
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
	return files, replaceREADMESections(files, comparisonStartMarker, comparisonEndMarker, block)
}

func comparisonMarkdown(report comparisonReport, examples []example) string {
	titles := make(map[string]string, len(examples))
	for _, item := range examples {
		titles[item.Slug] = item.Title
	}
	var b strings.Builder
	b.WriteString(comparisonStartMarker)
	fmt.Fprintf(&b, "\n\nThe official Mermaid CLI %s and `emd` rendered the same sources on %s (%s; %s) with %s and Node.js %s. The reference outputs and measurements are in [`docs/examples/versus`](docs/examples/versus). Mermaid needs Node.js and Chromium at render time; `emd` needs its single native binary.\n\n", report.MermaidVersion, report.Platform, report.CPUModel, report.Kernel, report.ChromeVersion, report.NodeVersion)
	b.WriteString("Mermaid times include the npx launcher and its package resolution check. They measure that command end to end, not an isolated browser render.\n\n")
	fmt.Fprintf(&b, "Each time below is the median wall-clock time of %d renders after %d warm-up runs, measured with %s on one host. SVG sizes are bytes. Deterministic means two runs produced identical files. These measurements describe this host, not every machine.\n\n", report.MeasuredRuns, report.WarmupRuns, report.HyperfineVersion)
	b.WriteString("| Example | emd median (ms) | Mermaid median (ms) | emd SVG bytes | Mermaid SVG bytes | emd deterministic | Mermaid deterministic |\n")
	b.WriteString("|---|---:|---:|---:|---:|:---:|:---:|\n")
	index := make(map[string]timingEntry, len(report.Examples))
	for _, item := range report.Examples {
		index[item.Slug] = item
		title := titles[item.Slug]
		if title == "" {
			title = item.Slug
		}
		fmt.Fprintf(&b, "| %s | %.3f | %.3f | %d | %d | %s | %s |\n", title, item.Emd.MedianMS, item.Mermaid.MedianMS, item.Emd.SVGBytes, item.Mermaid.SVGBytes, yesNo(item.Emd.Deterministic), yesNo(item.Mermaid.Deterministic))
	}
	b.WriteString("\nRun `just versus` to repeat the complete comparison. It renders every example twice with each renderer, records the pinned Mermaid CLI version and host toolchain, and uses these commands for the warm timing runs:\n")
	if len(report.Examples) > 0 {
		first := report.Examples[0]
		fmt.Fprintf(&b, "\n```sh\nhyperfine --warmup %d --runs %d -- \\\n  '%s'\nhyperfine --warmup %d --runs %d -- \\\n  '%s'\n```\n", report.WarmupRuns, report.MeasuredRuns, first.Emd.Command, report.WarmupRuns, report.MeasuredRuns, first.Mermaid.Command)
	}
	b.WriteString("\nThe comparison needs network access, Node.js, Chrome or Chromium, and Hyperfine. It is separate from `gen-check` and from the deterministic build.\n")
	for _, slug := range []string{"ci-pipeline", "auth-flow", "release-plan", "ko-release"} {
		item, ok := index[slug]
		if !ok {
			continue
		}
		title := titles[slug]
		fmt.Fprintf(&b, "\n### %s\n\n| elegant-mermaid | Mermaid |\n|---|---|\n| ![%s rendered by elegant-mermaid](docs/examples/%s.svg) | ![%s rendered by Mermaid](docs/examples/versus/%s.mermaid.svg) |\n", title, title, slug, title, item.Slug)
	}
	b.WriteString("\nMermaid is the better choice when you need its wider set of themes, layout controls, and integrations with web applications. The Mermaid SVGs here keep text and CSS in the image; the `emd` SVGs use glyph paths so their labels do not need host fonts.\n\n")
	b.WriteString(comparisonEndMarker)
	return b.String()
}

func yesNo(value bool) string {
	if value {
		return "yes"
	}
	return "no"
}
