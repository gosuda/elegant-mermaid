package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"math"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"sync"
)

const defaultKinds = "flowchart,class,state,er,requirement,usecase,c4,agentflow,swimlane"

type options struct {
	emd, baseEMD, baseRoot, kinds string
	jobs                          int
	write, list, nativeOnly       bool
}
type metric struct {
	Schema    int   `json:"schema"`
	HardOK    bool  `json:"hard_ok"`
	Nodes     int64 `json:"nodes"`
	Mean      int64 `json:"mean_node_extent"`
	Crossings int64 `json:"crossings"`
	Bends     int64 `json:"bends"`
	Against   int64 `json:"against_flow_edges"`
	Length    int64 `json:"total_route_length"`
	Area      int64 `json:"canvas_area"`
	Cost      int64 `json:"soft_cost"`
}
type costTerms struct {
	Crossings int64
	Bends     int64
	Against   int64
	Length    int64
	Area      int64
	Total     int64
}
type score struct {
	Crossings int64 `json:"crossings"`
	Cost      int64 `json:"soft_cost"`
}
type fixture struct {
	Path             string
	Ours, Dagre, ELK metric
}
type exception struct {
	Path     string `json:"path"`
	Best     string `json:"best"`
	BestCost int64  `json:"best_soft_cost"`
	Ours     score  `json:"ours"`
	Dagre    score  `json:"dagre"`
	ELK      score  `json:"elk"`
}
type record struct {
	Schema     int         `json:"schema"`
	Fixtures   int         `json:"fixtures"`
	Crossings  int64       `json:"crossings"`
	Cost       int64       `json:"soft_cost"`
	Exceptions []exception `json:"exceptions"`
}

const recordPath = "corpus/quality-exceptions.json"

func main() { os.Exit(execute(os.Args[1:], os.Stdout, os.Stderr)) }

func execute(args []string, out, errOut io.Writer) int {
	o, err := parseFlags(args, errOut)
	if errors.Is(err, flag.ErrHelp) {
		return 0
	}
	if err != nil {
		_, _ = fmt.Fprintln(errOut, err)
		return 2
	}
	passed, err := run(o, out, errOut)
	if err != nil {
		_, _ = fmt.Fprintln(errOut, err)
		return 2
	}
	if !passed {
		return 1
	}
	return 0
}

func parseFlags(args []string, out io.Writer) (options, error) {
	var o options
	f := flag.NewFlagSet("quality", flag.ContinueOnError)
	f.SetOutput(out)
	f.StringVar(&o.emd, "emd", "bin/emd-go", "metric scoring executable")
	f.StringVar(&o.baseEMD, "base-emd", "", "optional base executable for full per-fixture comparison")
	f.StringVar(&o.baseRoot, "base-root", "", "base checkout for -base-emd (default: parent of the executable's bin directory)")
	f.StringVar(&o.kinds, "kinds", defaultKinds, "comma-separated layered kinds")
	f.IntVar(&o.jobs, "jobs", runtime.NumCPU(), "maximum concurrent fixtures")
	f.BoolVar(&o.write, "write", false, "rewrite the committed fixture list and quality record (parent only)")
	f.BoolVar(&o.list, "list", false, "print the selected fixture paths without scoring or writing files")
	if err := f.Parse(args); err != nil {
		return o, err
	}
	if f.NArg() != 0 || o.jobs < 1 || o.emd == "" {
		return o, errors.New("expected flags only, nonempty -emd, and -jobs >= 1")
	}
	_, err := selectedKinds(o.kinds)
	return o, err
}

func selectedKinds(text string) ([]string, error) {
	allowed := strings.Split(defaultKinds, ",")
	kinds := strings.Split(text, ",")
	for _, kind := range kinds {
		if !slices.Contains(allowed, kind) {
			return nil, fmt.Errorf("invalid layered kind %q", kind)
		}
	}
	return kinds, nil
}

func fixturePaths(root, kinds string) ([]string, error) {
	selected, err := selectedKinds(kinds)
	if err != nil {
		return nil, err
	}
	data, err := os.ReadFile(filepath.Join(root, "corpus/verdicts.json"))
	if err != nil {
		return nil, err
	}
	var verdicts map[string]struct {
		Accept bool   `json:"accept"`
		Kind   string `json:"kind"`
	}
	if err := json.Unmarshal(data, &verdicts); err != nil {
		return nil, fmt.Errorf("corpus/verdicts.json: %w", err)
	}
	paths := make([]string, 0)
	for path, verdict := range verdicts {
		if verdict.Accept && slices.Contains(selected, verdict.Kind) {
			paths = append(paths, path)
		}
	}
	slices.Sort(paths)
	return paths, nil
}

func pathBytes(paths []string) []byte {
	if len(paths) == 0 {
		return []byte{}
	}
	return []byte(strings.Join(paths, "\n") + "\n")
}

func compareFile(path string, expected []byte, write bool) (bool, error) {
	if write {
		return true, os.WriteFile(path, expected, 0o644)
	}
	actual, err := os.ReadFile(path)
	if err != nil {
		return false, err
	}
	return bytes.Equal(actual, expected), nil
}

func prepareFixtures(o options, out, errOut io.Writer) ([]string, bool, error) {
	paths, err := fixturePaths(".", o.kinds)
	if err != nil {
		return nil, false, err
	}
	list := pathBytes(paths)
	if _, err := out.Write(list); err != nil {
		return nil, false, err
	}
	if o.list {
		return paths, true, nil
	}
	listOK, err := compareFile("corpus/quality-corpus.txt", list, o.write)
	if err != nil {
		return nil, false, err
	}
	if !listOK {
		_, _ = fmt.Fprintln(errOut, "corpus/quality-corpus.txt differs from computed fixture set")
	}
	return paths, listOK, nil
}

func baseCheckoutRoot(o options) (string, error) {
	if o.baseRoot != "" {
		return filepath.Abs(o.baseRoot)
	}
	abs, err := filepath.Abs(o.baseEMD)
	if err != nil {
		return "", err
	}
	if filepath.Base(filepath.Dir(abs)) != "bin" {
		return "", errors.New("base executable is not in a checkout bin directory; pass -base-root")
	}
	return filepath.Dir(filepath.Dir(abs)), nil
}

func executablePath(path string) (string, error) {
	if !strings.ContainsRune(path, os.PathSeparator) {
		return path, nil
	}
	return filepath.Abs(path)
}

type baseInputs struct {
	fixtures []fixture
	hashes   map[string]string
	refs     map[string]string
}

func collectBaseInputs(o options) (baseInputs, error) {
	var out baseInputs
	if o.baseEMD == "" {
		return out, nil
	}
	baseRoot, err := baseCheckoutRoot(o)
	if err != nil {
		return out, err
	}
	basePaths, err := fixturePaths(baseRoot, o.kinds)
	if err != nil {
		return out, err
	}
	out.refs, err = pinnedReferenceVersions(filepath.Join(baseRoot, "tools/upstream-oracle/package.json"))
	if err != nil {
		return out, err
	}
	out.hashes, err = hashFixtureFiles(baseRoot, basePaths)
	if err != nil {
		return out, err
	}
	baseExec, err := executablePath(o.baseEMD)
	if err != nil {
		return out, err
	}
	baseOpts := o
	baseOpts.emd = baseExec
	baseOpts.nativeOnly = true
	out.fixtures, err = collect(baseOpts, baseRoot, basePaths)
	return out, err
}

func emitBaseComparison(base baseInputs, candidate []fixture, errOut io.Writer) error {
	candRefs, err := pinnedReferenceVersions("tools/upstream-oracle/package.json")
	if err != nil {
		return err
	}
	candHashes, err := hashFixtureFiles(".", pathsOfFixtures(candidate))
	if err != nil {
		return err
	}
	lines, err := compareBaseCandidate(base.fixtures, candidate, base.hashes, candHashes, base.refs, candRefs)
	if err != nil {
		return err
	}
	for _, line := range lines {
		_, _ = fmt.Fprintln(errOut, line)
	}
	return nil
}

func pathsOfFixtures(fixtures []fixture) []string {
	paths := make([]string, len(fixtures))
	for i, f := range fixtures {
		paths[i] = f.Path
	}
	return paths
}

func finishRun(o options, fixtures []fixture, listOK bool, out, errOut io.Writer) (bool, error) {
	computed, data, err := measureRecord(fixtures)
	if err != nil {
		return false, err
	}
	ratchetOK, err := checkRecord(o.write, computed, data, errOut)
	if err != nil {
		return false, err
	}
	checks := evaluate(fixtures)
	if err := printReport(out, fixtures, checks, ratchetOK); err != nil {
		return false, err
	}
	return listOK && checks[0] && ratchetOK, nil
}

func run(o options, out, errOut io.Writer) (bool, error) {
	paths, listOK, err := prepareFixtures(o, out, errOut)
	if err != nil {
		return false, err
	}
	if o.list {
		return true, nil
	}
	base, err := collectBaseInputs(o)
	if err != nil {
		return false, err
	}
	fixtures, err := collect(o, ".", paths)
	if err != nil {
		return false, err
	}
	if o.baseEMD != "" {
		if err := emitBaseComparison(base, fixtures, errOut); err != nil {
			return false, err
		}
	}
	return finishRun(o, fixtures, listOK, out, errOut)
}

func checkRecord(write bool, computed record, data []byte, errOut io.Writer) (bool, error) {
	if write {
		return true, os.WriteFile(recordPath, data, 0o644)
	}
	committedData, err := os.ReadFile(recordPath)
	if err != nil {
		return false, err
	}
	if bytes.Equal(committedData, data) {
		return true, nil
	}
	committed, err := readRecord(committedData, computed.Schema)
	if err != nil {
		return false, fmt.Errorf("%s: %w", recordPath, err)
	}
	sharedLines, hasWorseOutlier := sharedExceptionChanges(committed, computed)
	for _, line := range sharedLines {
		_, _ = fmt.Fprintf(errOut, "%s: %s\n", recordPath, line)
	}
	problems := regressions(committed, computed)
	for _, problem := range problems {
		_, _ = fmt.Fprintf(errOut, "%s: %s\n", recordPath, problem)
	}
	if len(problems) == 0 {
		if hasWorseOutlier {
			_, _ = fmt.Fprintf(errOut, "%s: aggregate totals hold, but shared exceptions worsened; reviewer decision required before tightening with go run ./tools/quality -write\n", recordPath)
		} else {
			_, _ = fmt.Fprintf(errOut, "%s: the layouts improve on the record; tighten it with go run ./tools/quality -write\n", recordPath)
		}
	}
	return len(problems) == 0, nil
}

func sharedExceptionChanges(committed, computed record) ([]string, bool) {
	baseByPath := make(map[string]exception, len(committed.Exceptions))
	for _, e := range committed.Exceptions {
		baseByPath[e.Path] = e
	}
	var lines []string
	worseOutlier := false
	for _, cur := range computed.Exceptions {
		prev, ok := baseByPath[cur.Path]
		if !ok || prev.Ours == cur.Ours {
			continue
		}
		dc := cur.Ours.Crossings - prev.Ours.Crossings
		ds := cur.Ours.Cost - prev.Ours.Cost
		worse := dc > 0 || ds > 0
		if worse {
			worseOutlier = true
		}
		note := ""
		if worse {
			note = " (worse outlier; reviewer decision required)"
		}
		lines = append(lines, fmt.Sprintf("shared exception %s: crossings %d -> %d (%+d), soft_cost %d -> %d (%+d)%s",
			cur.Path, prev.Ours.Crossings, cur.Ours.Crossings, dc, prev.Ours.Cost, cur.Ours.Cost, ds, note))
	}
	return lines, worseOutlier
}

func pinnedReferenceVersions(pkgPath string) (map[string]string, error) {
	raw, err := os.ReadFile(pkgPath)
	if err != nil {
		return nil, err
	}
	var pkg struct {
		Dependencies map[string]string `json:"dependencies"`
	}
	if err := json.Unmarshal(raw, &pkg); err != nil {
		return nil, err
	}
	out := make(map[string]string, 2)
	for _, dep := range []string{"@dagrejs/dagre", "elkjs"} {
		ver, ok := pkg.Dependencies[dep]
		if !ok || ver == "" {
			return nil, fmt.Errorf("%s: missing pinned dependency %s", pkgPath, dep)
		}
		out[dep] = ver
	}
	return out, nil
}

func hashFixtureFiles(root string, paths []string) (map[string]string, error) {
	out := make(map[string]string, len(paths))
	for _, p := range paths {
		raw, err := os.ReadFile(filepath.Join(root, p))
		if err != nil {
			return nil, err
		}
		sum := sha256.Sum256(raw)
		out[p] = hex.EncodeToString(sum[:])
	}
	return out, nil
}

func checkBaseReferenceVersions(baseRefs, candRefs map[string]string) error {
	for _, dep := range []string{"@dagrejs/dagre", "elkjs"} {
		if baseRefs[dep] == "" || baseRefs[dep] != candRefs[dep] {
			return fmt.Errorf("pinned reference version mismatch for %s (%q vs %q)", dep, baseRefs[dep], candRefs[dep])
		}
	}
	return nil
}

func baseComparisonLine(path string, inputChanged bool, b, c metric) string {
	cause := "layout changed"
	if inputChanged {
		cause = "input changed"
	}
	dc := c.Crossings - b.Crossings
	ds := c.Cost - b.Cost
	note := ""
	if !inputChanged && (dc > 0 || ds > 0) {
		note = " (worse outlier; reviewer decision required)"
	}
	return fmt.Sprintf("compare %s [%s]: crossings %d -> %d (%+d), soft_cost %d -> %d (%+d)%s",
		path, cause, b.Crossings, c.Crossings, dc, b.Cost, c.Cost, ds, note)
}

func sameLayoutMetrics(b, c metric) bool {
	return b.Crossings == c.Crossings && b.Cost == c.Cost && b.Bends == c.Bends && b.Against == c.Against && b.Length == c.Length && b.Area == c.Area
}

func compareBaseCandidate(base, candidate []fixture, baseHashes, candHashes, baseRefs, candRefs map[string]string) ([]string, error) {
	if len(base) != len(candidate) {
		return nil, fmt.Errorf("fixture list length changed (%d vs %d)", len(base), len(candidate))
	}
	if err := checkBaseReferenceVersions(baseRefs, candRefs); err != nil {
		return nil, err
	}
	var lines []string
	for i := range candidate {
		if base[i].Path != candidate[i].Path {
			return nil, fmt.Errorf("fixture order mismatch at %d (%s vs %s)", i, base[i].Path, candidate[i].Path)
		}
		path := candidate[i].Path
		inputChanged := baseHashes[path] != candHashes[path]
		b, c := base[i].Ours, candidate[i].Ours
		if !inputChanged && sameLayoutMetrics(b, c) {
			continue
		}
		lines = append(lines, baseComparisonLine(path, inputChanged, b, c))
	}
	return lines, nil
}

func decomposeCost(m metric) costTerms {
	nodes := max(int64(1), m.Nodes)
	mean := max(int64(1), m.Mean)

	lenTerm := m.Length / mean

	var areaNum, denom, areaQuot big.Int
	areaNum.SetInt64(m.Area)
	denom.SetInt64(mean)
	denom.Mul(&denom, big.NewInt(mean))
	denom.Mul(&denom, big.NewInt(nodes))
	areaQuot.Div(&areaNum, &denom)
	areaTerm := areaQuot.Int64()

	crossTerm := 10 * m.Crossings
	bendTerm := 2 * m.Bends
	againstTerm := 5 * m.Against
	return costTerms{
		Crossings: crossTerm,
		Bends:     bendTerm,
		Against:   againstTerm,
		Length:    lenTerm,
		Area:      areaTerm,
		Total:     crossTerm + bendTerm + againstTerm + lenTerm + areaTerm,
	}
}

func diffCostTerms(ours, ref metric) (costTerms, string, int64) {
	o := decomposeCost(ours)
	r := decomposeCost(ref)
	diff := costTerms{
		Crossings: o.Crossings - r.Crossings,
		Bends:     o.Bends - r.Bends,
		Against:   o.Against - r.Against,
		Length:    o.Length - r.Length,
		Area:      o.Area - r.Area,
		Total:     o.Total - r.Total,
	}
	terms := []struct {
		name  string
		delta int64
	}{
		{"crossings", diff.Crossings},
		{"bends", diff.Bends},
		{"against_flow", diff.Against},
		{"route_length", diff.Length},
		{"area", diff.Area},
	}
	bestName := "none"
	bestVal := int64(0)
	for _, term := range terms {
		if term.delta > bestVal {
			bestName, bestVal = term.name, term.delta
		}
	}
	return diff, bestName, bestVal
}

func readRecord(data []byte, schema int) (record, error) {
	var b record
	if err := json.Unmarshal(data, &b); err != nil {
		return b, err
	}
	if b.Schema != schema {
		return b, fmt.Errorf("schema %d, want %d; regenerate it with go run ./tools/quality -write", b.Schema, schema)
	}
	canonical, err := encodeRecord(b)
	if err != nil {
		return b, err
	}
	if !bytes.Equal(data, canonical) {
		return b, errors.New("expected one compact, path-sorted JSON record with a final newline")
	}
	if b.Fixtures < len(b.Exceptions) || b.Crossings < 0 || b.Cost < 0 {
		return b, errors.New("invalid fixture count or negative total")
	}
	return b, b.validateExceptions()
}

func (b record) validateExceptions() error {
	remaining := score{b.Crossings, b.Cost}
	last := ""
	for _, e := range b.Exceptions {
		if e.Path <= last || !e.valid() {
			return fmt.Errorf("invalid or repeated exception %q", e.Path)
		}
		if e.Ours.Crossings > remaining.Crossings || e.Ours.Cost > remaining.Cost {
			return errors.New("exception scores exceed recorded totals")
		}
		remaining.Crossings -= e.Ours.Crossings
		remaining.Cost -= e.Ours.Cost
		last = e.Path
	}
	if b.Fixtures == len(b.Exceptions) && remaining != (score{}) {
		return errors.New("recorded totals differ from the sum of all fixtures")
	}
	return nil
}

func (e exception) valid() bool {
	if min(e.Ours.Crossings, e.Ours.Cost, e.Dagre.Crossings, e.Dagre.Cost, e.ELK.Crossings, e.ELK.Cost) < 0 {
		return false
	}
	f := fixture{Ours: metric{Cost: e.Ours.Cost}, Dagre: metric{Cost: e.Dagre.Cost}, ELK: metric{Cost: e.ELK.Cost}}
	name, best := bestBaseline(f)
	return e.Best == name && e.BestCost == best.Cost && isException(f)
}

func regressions(committed, computed record) []string {
	if committed.Fixtures != computed.Fixtures {
		return []string{fmt.Sprintf("the record covers %d fixtures, the fixture set has %d; regenerate it with go run ./tools/quality -write", committed.Fixtures, computed.Fixtures)}
	}
	var problems []string
	if computed.Crossings > committed.Crossings {
		problems = append(problems, fmt.Sprintf("total crossings rose from %d to %d", committed.Crossings, computed.Crossings))
	}
	if computed.Cost > committed.Cost {
		problems = append(problems, fmt.Sprintf("total soft cost rose from %d to %d", committed.Cost, computed.Cost))
	}
	known := make(map[string]bool, len(committed.Exceptions))
	for _, e := range committed.Exceptions {
		known[e.Path] = true
	}
	for _, e := range computed.Exceptions {
		if !known[e.Path] {
			problems = append(problems, "new exception "+e.Path)
		}
	}
	return problems
}

func collect(o options, root string, paths []string) ([]fixture, error) {
	fixtures := make([]fixture, len(paths))
	errs := make([]error, len(paths))
	jobs := make(chan int)
	var workers sync.WaitGroup
	for range min(o.jobs, len(paths)) {
		workers.Go(func() {
			for index := range jobs {
				fixtures[index], errs[index] = readFixture(root, o.emd, paths[index], o.nativeOnly)
			}
		})
	}
	for index := range paths {
		jobs <- index
	}
	close(jobs)
	workers.Wait()
	for _, err := range errs {
		if err != nil {
			return nil, err
		}
	}
	return fixtures, nil
}

func readFixture(root, emd, path string, nativeOnly bool) (fixture, error) {
	f := fixture{Path: path}
	targets := []*metric{&f.Ours, &f.Dagre, &f.ELK}
	engines := []string{"", "dagre", "elk"}
	if nativeOnly {
		engines = engines[:1]
	}
	for index, engine := range engines {
		args, err := metricArgs(root, path, engine)
		if err != nil {
			return f, err
		}
		m, err := readMetric(root, emd, args)
		if err != nil {
			return f, fmt.Errorf("%s (%s): %w", path, engine, err)
		}
		*targets[index] = m
	}
	return f, nil
}

func metricArgs(root, path, engine string) ([]string, error) {
	if engine == "" {
		return []string{"layout", "--metrics", path}, nil
	}
	dump := filepath.Join("corpus/.cache/quality", path+"."+engine+".json")
	if _, err := os.Stat(filepath.Join(root, dump)); err != nil {
		return nil, fmt.Errorf("baseline %s: %w", dump, err)
	}
	return []string{"layout", "--metrics", "--dump", dump}, nil
}

func readMetric(root, emd string, args []string) (metric, error) {
	cmd := exec.Command(emd, args...)
	cmd.Dir = root
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	data, err := cmd.Output()
	if err != nil {
		return metric{}, fmt.Errorf("%s %s: %w: %s", emd, strings.Join(args, " "), err, strings.TrimSpace(stderr.String()))
	}
	return decodeMetric(data)
}

func decodeMetric(data []byte) (metric, error) {
	var m metric
	var fields map[string]json.RawMessage
	if err := json.Unmarshal(data, &fields); err != nil {
		return m, err
	}
	keys := []string{"schema", "hard_ok", "nodes", "mean_node_extent", "crossings", "bends", "against_flow_edges", "total_route_length", "canvas_area", "soft_cost"}
	for _, key := range keys {
		value, ok := fields[key]
		if !ok || bytes.Equal(value, []byte("null")) {
			return m, fmt.Errorf("missing metric %s", key)
		}
	}
	if err := json.Unmarshal(data, &m); err != nil {
		return m, err
	}
	if m.Schema != 1 {
		return m, fmt.Errorf("unsupported metric schema %d", m.Schema)
	}
	values := []int64{m.Nodes, m.Mean, m.Crossings, m.Bends, m.Against, m.Length, m.Area, m.Cost}
	if slices.Min(values) < 0 || m.Mean < 1 {
		return m, errors.New("invalid negative metric or zero mean_node_extent")
	}
	return m, nil
}

func scaledCompare(a, scaleA, b, scaleB int64) int {
	var left, right big.Int
	left.Mul(big.NewInt(a), big.NewInt(scaleA))
	right.Mul(big.NewInt(b), big.NewInt(scaleB))
	return left.Cmp(&right)
}

func bestBaseline(f fixture) (string, metric) {
	if f.ELK.Cost < f.Dagre.Cost {
		return "elk", f.ELK
	}
	return "dagre", f.Dagre
}

func isException(f fixture) bool {
	_, best := bestBaseline(f)
	return scaledCompare(f.Ours.Cost, 100, best.Cost, 120) > 0
}

func measureRecord(fixtures []fixture) (record, []byte, error) {
	b := record{Schema: 2, Fixtures: len(fixtures)}
	for _, f := range fixtures {
		if f.Ours.Crossings > math.MaxInt64-b.Crossings || f.Ours.Cost > math.MaxInt64-b.Cost {
			return b, nil, errors.New("the total of our scores overflows int64")
		}
		b.Crossings += f.Ours.Crossings
		b.Cost += f.Ours.Cost
		if !isException(f) {
			continue
		}
		name, best := bestBaseline(f)
		b.Exceptions = append(b.Exceptions, exception{f.Path, name, best.Cost, score{f.Ours.Crossings, f.Ours.Cost}, score{f.Dagre.Crossings, f.Dagre.Cost}, score{f.ELK.Crossings, f.ELK.Cost}})
	}
	data, err := encodeRecord(b)
	return b, data, err
}

func encodeRecord(b record) ([]byte, error) {
	if b.Exceptions == nil {
		b.Exceptions = []exception{}
	}
	slices.SortFunc(b.Exceptions, func(x, y exception) int { return strings.Compare(x.Path, y.Path) })
	var out bytes.Buffer
	encoder := json.NewEncoder(&out)
	encoder.SetEscapeHTML(false)
	if err := encoder.Encode(b); err != nil {
		return nil, err
	}
	return out.Bytes(), nil
}

func evaluate(fixtures []fixture) [4]bool {
	checks := [4]bool{true, true, true, true}
	var crossings, costs [3]big.Int
	exceptions := int64(0)
	for _, f := range fixtures {
		checks[0] = checks[0] && f.Ours.HardOK
		for index, m := range []metric{f.Ours, f.Dagre, f.ELK} {
			crossings[index].Add(&crossings[index], big.NewInt(m.Crossings))
			costs[index].Add(&costs[index], big.NewInt(m.Cost))
		}
		if isException(f) {
			exceptions++
		}
	}
	checks[1] = crossings[0].Cmp(&crossings[1]) <= 0 && crossings[0].Cmp(&crossings[2]) <= 0
	checks[2] = costs[0].Cmp(&costs[1]) <= 0 && costs[0].Cmp(&costs[2]) <= 0
	checks[3] = scaledCompare(exceptions, 20, int64(len(fixtures)), 1) <= 0
	return checks
}

func addCostTerms(sum *costTerms, m metric) {
	terms := decomposeCost(m)
	sum.Crossings += terms.Crossings
	sum.Bends += terms.Bends
	sum.Against += terms.Against
	sum.Length += terms.Length
	sum.Area += terms.Area
	sum.Total += terms.Total
}

func printExceptionTerms(out io.Writer, f fixture) error {
	bestName, bestMetric := bestBaseline(f)
	diff, largestName, largestVal := diffCostTerms(f.Ours, bestMetric)
	_, err := fmt.Fprintf(out, "  terms(%s vs %s): crossings=%+d bends=%+d against_flow=%+d route_length=%+d area=%+d total=%+d largest_excess=%s(%+d)\n",
		f.Path, bestName, diff.Crossings, diff.Bends, diff.Against, diff.Length, diff.Area, diff.Total, largestName, largestVal)
	return err
}

func printVerdicts(out io.Writer, checks [4]bool, ratchetOK bool) error {
	verdicts := []struct {
		name string
		pass bool
		word [2]string
	}{
		{"gate 1 hard constraints", checks[0], [2]string{"FAIL", "PASS"}},
		{"gate 2 no regression from " + recordPath, ratchetOK, [2]string{"FAIL", "PASS"}},
		{"target 1 total crossings", checks[1], [2]string{"not met", "met"}},
		{"target 2 total soft cost", checks[2], [2]string{"not met", "met"}},
		{"target 3 exceptions <= 5 percent", checks[3], [2]string{"not met", "met"}},
	}
	for _, v := range verdicts {
		word := v.word[0]
		if v.pass {
			word = v.word[1]
		}
		if _, err := fmt.Fprintf(out, "%s: %s\n", v.name, word); err != nil {
			return err
		}
	}
	return nil
}

func printReport(out io.Writer, fixtures []fixture, checks [4]bool, ratchetOK bool) error {
	var sumOurs, sumBest costTerms
	for _, f := range fixtures {
		exc := isException(f)
		_, err := fmt.Fprintf(out, "%s ours=%d/%d dagre=%d/%d elk=%d/%d exception=%t\n", f.Path, f.Ours.Crossings, f.Ours.Cost, f.Dagre.Crossings, f.Dagre.Cost, f.ELK.Crossings, f.ELK.Cost, exc)
		if err != nil {
			return err
		}
		_, bestMetric := bestBaseline(f)
		addCostTerms(&sumOurs, f.Ours)
		addCostTerms(&sumBest, bestMetric)
		if exc {
			if err := printExceptionTerms(out, f); err != nil {
				return err
			}
		}
	}
	if len(fixtures) > 0 {
		if _, err := fmt.Fprintf(out, "term deltas vs best baseline: crossings=%+d bends=%+d against_flow=%+d route_length=%+d area=%+d total=%+d\n",
			sumOurs.Crossings-sumBest.Crossings,
			sumOurs.Bends-sumBest.Bends,
			sumOurs.Against-sumBest.Against,
			sumOurs.Length-sumBest.Length,
			sumOurs.Area-sumBest.Area,
			sumOurs.Total-sumBest.Total); err != nil {
			return err
		}
	}
	return printVerdicts(out, checks, ratchetOK)
}
