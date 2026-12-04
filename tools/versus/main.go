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
	for _, tool := range []string{"npx", "hyperfine"} {
		if _, err := exec.LookPath(tool); err != nil {
			return fmt.Errorf("required tool %s is not installed", tool)
		}
	}
	browser, err := browserExecutable()
	if err != nil {
		return err
	}
	version, err := output(runOptions{root: root, browser: browser}, "npx", "-y", mermaidPackage, "--version")
	if err != nil {
		return err
	}
	chromeVersion, err := output(runOptions{root: root}, browser, "--version")
	if err != nil {
		return err
	}
	nodeVersion, err := output(runOptions{root: root}, "node", "--version")
	if err != nil {
		return err
	}
	hyperfineVersion, err := output(runOptions{root: root}, "hyperfine", "--version")
	if err != nil {
		return err
	}
	kernel, err := output(runOptions{root: root}, "uname", "-sr")
	if err != nil {
		return err
	}
	cpuModel, err := cpuModelName()
	if err != nil {
		return err
	}
	catalog, err := readCatalog(root)
	if err != nil {
		return err
	}
	temporary, err := os.MkdirTemp("", "emd-versus")
	if err != nil {
		return err
	}
	defer func() { _ = os.RemoveAll(temporary) }()
	config := filepath.Join(temporary, "puppeteer.json")
	if err := os.WriteFile(config, []byte("{\"args\":[\"--no-sandbox\"]}\n"), 0o600); err != nil {
		return err
	}
	if err := os.MkdirAll(filepath.Join(root, "docs", "examples", "versus"), 0o755); err != nil {
		return err
	}
	result := comparison{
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
		Examples:         make([]measurement, 0, len(catalog)),
	}
	for _, entry := range catalog {
		item, err := compareOne(root, temporary, config, browser, entry.Slug)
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

func compareOne(root, temporary, config, browser, slug string) (measurement, error) {
	source := filepath.Join("docs", "examples", slug+".mmd")
	emdPath := filepath.Join(root, "docs", "examples", slug+".svg")
	mermaidPath := filepath.Join(root, "docs", "examples", "versus", slug+".mermaid.svg")
	mermaidArgs := []string{"-y", mermaidPackage, "-i", filepath.Join(root, source), "-o", mermaidPath, "--puppeteerConfigFile", config, "-b", "white"}
	if _, err := output(runOptions{root: root, browser: browser}, "npx", mermaidArgs...); err != nil {
		return measurement{}, err
	}
	mermaidRepeat := filepath.Join(temporary, slug+".mermaid-repeat.svg")
	mermaidArgs[5] = mermaidRepeat
	if _, err := output(runOptions{root: root, browser: browser}, "npx", mermaidArgs...); err != nil {
		return measurement{}, err
	}
	mermaidSame, err := identicalFiles(mermaidPath, mermaidRepeat)
	if err != nil {
		return measurement{}, err
	}
	mermaidCommand := "npx -y " + mermaidPackage + " -i " + source + " -o OUTPUT --puppeteerConfigFile CONFIG -b white"
	mermaidTiming, err := measure(root, temporary, slug+".mermaid", append([]string{"npx"}, mermaidArgs...), runOptions{root: root, browser: browser})
	if err != nil {
		return measurement{}, err
	}
	mermaidTiming.Command = mermaidCommand
	mermaidTiming.Deterministic = mermaidSame
	mermaidBytes, err := os.ReadFile(mermaidPath)
	if err != nil {
		return measurement{}, err
	}
	mermaidTiming.SVGBytes = len(mermaidBytes)

	emdOutput := filepath.Join(temporary, slug+".emd.svg")
	emdArgs := []string{"render", "-e", "svg", "--svg-text", "paths", "-t", "elegant-light", "-o", emdOutput, filepath.Join(root, source)}
	if _, err := output(runOptions{root: root}, filepath.Join(root, "bin", "emd-go"), emdArgs...); err != nil {
		return measurement{}, err
	}
	emdRepeat := filepath.Join(temporary, slug+".emd-repeat.svg")
	emdArgs[len(emdArgs)-2] = emdRepeat
	if _, err := output(runOptions{root: root}, filepath.Join(root, "bin", "emd-go"), emdArgs...); err != nil {
		return measurement{}, err
	}
	emdSame, err := identicalFiles(emdOutput, emdRepeat)
	if err != nil {
		return measurement{}, err
	}
	emdTiming, err := measure(root, temporary, slug+".emd", append([]string{filepath.Join(root, "bin", "emd-go")}, emdArgs...), runOptions{root: root})
	if err != nil {
		return measurement{}, err
	}
	emdTiming.Command = "bin/emd-go render -e svg --svg-text paths -t elegant-light -o OUTPUT " + source
	emdTiming.Deterministic = emdSame
	emdBytes, err := os.ReadFile(emdPath)
	if err != nil {
		return measurement{}, err
	}
	emdTiming.SVGBytes = len(emdBytes)
	return measurement{Slug: slug, Emd: emdTiming, Mermaid: mermaidTiming}, nil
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
