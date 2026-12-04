package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
)

const (
	mermaidPackage = "@mermaid-js/mermaid-cli@12.2.0"
	warmupRuns     = 2
	measuredRuns   = 5
)

type catalogEntry struct {
	Slug string `json:"slug"`
}

type comparison struct {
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
	Examples         []measurement `json:"examples"`
}

type measurement struct {
	Slug    string   `json:"slug"`
	Emd     renderer `json:"emd"`
	Mermaid renderer `json:"mermaid"`
}

type renderer struct {
	MedianMS      float64 `json:"median_ms"`
	MinMS         float64 `json:"min_ms"`
	MaxMS         float64 `json:"max_ms"`
	SVGBytes      int     `json:"svg_bytes"`
	Deterministic bool    `json:"deterministic"`
	Command       string  `json:"command"`
}

type hyperfineReport struct {
	Results []struct {
		Summary struct {
			WallClock struct {
				Median float64 `json:"median"`
				Min    float64 `json:"min"`
				Max    float64 `json:"max"`
			} `json:"time_wall_clock"`
		} `json:"summary"`
	} `json:"results"`
}

func main() {
	root, err := os.Getwd()
	if err != nil {
		fail(err)
	}
	if len(os.Args) > 1 {
		root = os.Args[1]
	}
	if err := compareAll(root); err != nil {
		fail(err)
	}
}

func fail(err error) {
	_, _ = fmt.Fprintf(os.Stderr, "versus: %v\n", err)
	os.Exit(1)
}

func compareAll(root string) error {
	environment, err := probeComparisonEnvironment(root)
	if err != nil {
		return err
	}
	catalog, err := readCatalog(root)
	if err != nil {
		return err
	}
	temporary, config, err := stageComparisonWorkspace(root)
	if err != nil {
		return err
	}
	defer func() { _ = os.RemoveAll(temporary) }()
	result := environment.report
	result.Examples = make([]measurement, 0, len(catalog))
	for _, entry := range catalog {
		item, err := compareOne(root, temporary, config, environment.browser, entry.Slug)
		if err != nil {
			return fmt.Errorf("%s: %w", entry.Slug, err)
		}
		result.Examples = append(result.Examples, item)
		fmt.Printf("%s: emd %.2f ms, Mermaid %.2f ms\n", item.Slug, item.Emd.MedianMS, item.Mermaid.MedianMS)
	}
	data, err := json.MarshalIndent(result, "", "  ")
	if err != nil {
		return err
	}
	path := filepath.Join(root, "docs", "examples", "versus", "measurements.json")
	return os.WriteFile(path, append(data, '\n'), 0o644)
}

type comparisonEnvironment struct {
	browser string
	report  comparison
}

func requireComparisonTools() error {
	for _, tool := range []string{"npx", "hyperfine"} {
		if _, err := exec.LookPath(tool); err != nil {
			return fmt.Errorf("required tool %s is not installed", tool)
		}
	}
	return nil
}

func probeComparisonEnvironment(root string) (comparisonEnvironment, error) {
	if err := requireComparisonTools(); err != nil {
		return comparisonEnvironment{}, err
	}
	browser, err := browserExecutable()
	if err != nil {
		return comparisonEnvironment{}, err
	}
	version, err := output(runOptions{root: root, browser: browser}, "npx", "-y", mermaidPackage, "--version")
	if err != nil {
		return comparisonEnvironment{}, err
	}
	chromeVersion, err := output(runOptions{root: root}, browser, "--version")
	if err != nil {
		return comparisonEnvironment{}, err
	}
	nodeVersion, err := output(runOptions{root: root}, "node", "--version")
	if err != nil {
		return comparisonEnvironment{}, err
	}
	hyperfineVersion, err := output(runOptions{root: root}, "hyperfine", "--version")
	if err != nil {
		return comparisonEnvironment{}, err
	}
	kernel, err := output(runOptions{root: root}, "uname", "-sr")
	if err != nil {
		return comparisonEnvironment{}, err
	}
	cpuModel, err := cpuModelName()
	if err != nil {
		return comparisonEnvironment{}, err
	}
	return comparisonEnvironment{
		browser: browser,
		report: comparison{
			MermaidPackage:   mermaidPackage,
			MermaidVersion:   strings.TrimSpace(string(version)),
			ChromeVersion:    strings.TrimSpace(string(chromeVersion)),
			NodeVersion:      strings.TrimSpace(string(nodeVersion)),
			HyperfineVersion: strings.TrimSpace(string(hyperfineVersion)),
			Platform:         runtime.GOOS + "/" + runtime.GOARCH,
			CPUModel:         cpuModel,
			Kernel:           strings.TrimSpace(string(kernel)),
			WarmupRuns:       warmupRuns,
			MeasuredRuns:     measuredRuns,
		},
	}, nil
}

func stageComparisonWorkspace(root string) (string, string, error) {
	temporary, err := os.MkdirTemp("", "emd-versus")
	if err != nil {
		return "", "", err
	}
	config := filepath.Join(temporary, "puppeteer.json")
	if err := os.WriteFile(config, []byte("{\"args\":[\"--no-sandbox\"]}\n"), 0o600); err != nil {
		_ = os.RemoveAll(temporary)
		return "", "", err
	}
	if err := os.MkdirAll(filepath.Join(root, "docs", "examples", "versus"), 0o755); err != nil {
		_ = os.RemoveAll(temporary)
		return "", "", err
	}
	return temporary, config, nil
}

func compareOne(root, temporary, config, browser, slug string) (measurement, error) {
	source := filepath.Join("docs", "examples", slug+".mmd")
	mermaid, err := benchmarkRenderer(root, temporary, rendererBenchmark{
		name:     slug + ".mermaid",
		first:    filepath.Join(root, "docs", "examples", "versus", slug+".mermaid.svg"),
		repeat:   filepath.Join(temporary, slug+".mermaid-repeat.svg"),
		sizePath: filepath.Join(root, "docs", "examples", "versus", slug+".mermaid.svg"),
		command:  "npx -y " + mermaidPackage + " -i " + source + " -o OUTPUT --puppeteerConfigFile CONFIG -b white",
		build: func(target string) (string, []string, runOptions) {
			return "npx", []string{"-y", mermaidPackage, "-i", filepath.Join(root, source), "-o", target, "--puppeteerConfigFile", config, "-b", "white"}, runOptions{root: root, browser: browser}
		},
	})
	if err != nil {
		return measurement{}, err
	}
	emd, err := benchmarkRenderer(root, temporary, rendererBenchmark{
		name:     slug + ".emd",
		first:    filepath.Join(temporary, slug+".emd.svg"),
		repeat:   filepath.Join(temporary, slug+".emd-repeat.svg"),
		sizePath: filepath.Join(root, "docs", "examples", slug+".svg"),
		command:  "bin/emd-go render -e svg --svg-text paths -t elegant-light -o OUTPUT " + source,
		build: func(target string) (string, []string, runOptions) {
			return filepath.Join(root, "bin", "emd-go"), []string{"render", "-e", "svg", "--svg-text", "paths", "-t", "elegant-light", "-o", target, filepath.Join(root, source)}, runOptions{root: root}
		},
	})
	if err != nil {
		return measurement{}, err
	}
	return measurement{Slug: slug, Emd: emd, Mermaid: mermaid}, nil
}

type rendererBenchmark struct {
	name     string
	first    string
	repeat   string
	sizePath string
	command  string
	build    func(target string) (string, []string, runOptions)
}

func benchmarkRenderer(root, temporary string, target rendererBenchmark) (renderer, error) {
	name, args, options := target.build(target.first)
	if _, err := output(options, name, args...); err != nil {
		return renderer{}, err
	}
	timedName, timedArgs, timedOptions := target.build(target.repeat)
	if _, err := output(timedOptions, timedName, timedArgs...); err != nil {
		return renderer{}, err
	}
	deterministic, err := identicalFiles(target.first, target.repeat)
	if err != nil {
		return renderer{}, err
	}
	timing, err := measure(root, temporary, target.name, append([]string{timedName}, timedArgs...), timedOptions)
	if err != nil {
		return renderer{}, err
	}
	timing.Command = target.command
	timing.Deterministic = deterministic
	sized, err := os.ReadFile(target.sizePath)
	if err != nil {
		return renderer{}, err
	}
	timing.SVGBytes = len(sized)
	return timing, nil
}

type runOptions struct {
	root    string
	browser string
}

func output(options runOptions, name string, args ...string) ([]byte, error) {
	cmd := exec.Command(name, args...)
	cmd.Dir = options.root
	if options.browser != "" {
		cmd.Env = append(os.Environ(), "PUPPETEER_SKIP_DOWNLOAD=true", "PUPPETEER_EXECUTABLE_PATH="+options.browser)
	}
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		return nil, fmt.Errorf("%s: %w: %s", name, err, bytes.TrimSpace(stderr.Bytes()))
	}
	return stdout.Bytes(), nil
}

func measure(root, temporary, name string, command []string, options runOptions) (renderer, error) {
	report := filepath.Join(temporary, name+".hyperfine.json")
	args := []string{"--warmup", strconv.Itoa(warmupRuns), "--runs", strconv.Itoa(measuredRuns), "--style", "none", "--export-json", report, "--", strings.Join(command, " ")}
	if _, err := output(runOptions{root: root, browser: options.browser}, "hyperfine", args...); err != nil {
		return renderer{}, err
	}
	data, err := os.ReadFile(report)
	if err != nil {
		return renderer{}, err
	}
	var parsed hyperfineReport
	if err := json.Unmarshal(data, &parsed); err != nil {
		return renderer{}, err
	}
	if len(parsed.Results) != 1 {
		return renderer{}, errors.New("hyperfine returned no timing result")
	}
	result := parsed.Results[0].Summary.WallClock
	if result.Median <= 0 || result.Min <= 0 || result.Max <= 0 {
		return renderer{}, errors.New("hyperfine returned an invalid wall-clock summary")
	}
	return renderer{MedianMS: result.Median * 1000, MinMS: result.Min * 1000, MaxMS: result.Max * 1000}, nil
}

func readCatalog(root string) ([]catalogEntry, error) {
	data, err := os.ReadFile(filepath.Join(root, "docs", "examples", "catalog.json"))
	if err != nil {
		return nil, err
	}
	var catalog []catalogEntry
	if err := json.Unmarshal(data, &catalog); err != nil {
		return nil, err
	}
	if len(catalog) == 0 {
		return nil, errors.New("docs/examples/catalog.json is empty")
	}
	return catalog, nil
}

func cpuModelName() (string, error) {
	data, err := os.ReadFile("/proc/cpuinfo")
	if err != nil {
		return "", err
	}
	for line := range strings.Lines(string(data)) {
		name, value, ok := strings.Cut(line, ":")
		if ok && strings.TrimSpace(name) == "model name" {
			return strings.TrimSpace(value), nil
		}
	}
	return "", errors.New("CPU model name is absent from /proc/cpuinfo")
}

func browserExecutable() (string, error) {
	if configured := os.Getenv("PUPPETEER_EXECUTABLE_PATH"); configured != "" {
		return configured, nil
	}
	for _, candidate := range []string{"google-chrome", "chromium", "chromium-browser"} {
		if path, err := exec.LookPath(candidate); err == nil {
			return path, nil
		}
	}
	return "", errors.New("set PUPPETEER_EXECUTABLE_PATH to an installed Chromium or Chrome binary")
}

func identicalFiles(first, second string) (bool, error) {
	left, err := os.ReadFile(first)
	if err != nil {
		return false, err
	}
	right, err := os.ReadFile(second)
	if err != nil {
		return false, err
	}
	return bytes.Equal(left, right), nil
}
