package main

import (
	"bytes"
	"io"
	"math"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func TestExceptionThreshold(t *testing.T) {
	for _, tc := range []struct {
		ours, best int64
		want       bool
	}{{120, 100, false}, {121, 100, true}, {0, 0, false}, {1, 0, true}, {math.MaxInt64, math.MaxInt64, false}} {
		f := fixture{Ours: metric{Cost: tc.ours}, Dagre: metric{Cost: tc.best}, ELK: metric{Cost: tc.best}}
		if got := isException(f); got != tc.want {
			t.Errorf("ours=%d best=%d: got %t want %t", tc.ours, tc.best, got, tc.want)
		}
	}
}

func TestExceptionPercentage(t *testing.T) {
	for _, tc := range []struct {
		count int
		want  bool
	}{{20, true}, {19, false}} {
		fixtures := make([]fixture, tc.count)
		for i := range fixtures {
			fixtures[i] = fixture{Ours: metric{HardOK: true, Cost: 100}, Dagre: metric{Cost: 100}, ELK: metric{Cost: 100}}
		}
		fixtures[0].Ours.Cost = 121
		if got := evaluate(fixtures)[3]; got != tc.want {
			t.Errorf("1/%d: got %t want %t", tc.count, got, tc.want)
		}
	}
}

func TestBestBaseline(t *testing.T) {
	for _, tc := range []struct {
		dagre, elk int64
		want       string
	}{{10, 10, "dagre"}, {9, 10, "dagre"}, {10, 9, "elk"}} {
		name, _ := bestBaseline(fixture{Dagre: metric{Cost: tc.dagre}, ELK: metric{Cost: tc.elk}})
		if name != tc.want {
			t.Errorf("%d/%d: %s", tc.dagre, tc.elk, name)
		}
	}
}

func TestQualityRejectsMalformedBaselines(t *testing.T) {
	writeFixtureVerdicts(t, map[string]fixtureVerdict{})
	if err := os.WriteFile("corpus/quality-corpus.txt", nil, 0o600); err != nil {
		t.Fatal(err)
	}
	const baseline = `{"schema":2,"fixtures":0,"crossings":0,"soft_cost":0,"exceptions":[]}`
	for _, tc := range []struct {
		name, input string
		want        int
	}{
		{"empty corpus", baseline + "\n", 0},
		{"impossible totals", `{"schema":2,"fixtures":0,"crossings":1,"soft_cost":1,"exceptions":[]}` + "\n", 2},
		{"second record", baseline + "\n" + baseline + "\n", 2},
		{"trailing garbage", baseline + "!\n", 2},
		{"missing line feed", baseline, 2},
		{"blank line", baseline + "\n\n", 2},
		{"extra space", " " + baseline + "\n", 2},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if err := os.WriteFile("corpus/quality-exceptions.json", []byte(tc.input), 0o600); err != nil {
				t.Fatal(err)
			}
			var diagnostics strings.Builder
			if got := execute(nil, io.Discard, &diagnostics); got != tc.want {
				t.Errorf("quality exited %d, want %d: %s", got, tc.want, diagnostics.String())
			}
		})
	}
}

func TestQualityAcceptsOnlyConsistentImprovements(t *testing.T) {
	writeFixtureVerdicts(t, map[string]fixtureVerdict{})
	computed, data, err := measureRecord([]fixture{{Path: "a"}, {Path: "b"}})
	if err != nil {
		t.Fatal(err)
	}
	entry := exception{Path: "a", Best: "dagre", BestCost: 100, Ours: score{2, 121}, Dagre: score{1, 100}, ELK: score{2, 100}}
	for _, tc := range []struct {
		name string
		edit func(*record)
	}{
		{"valid", nil},
		{"wrong tie winner", func(b *record) { b.Exceptions[0].Best = "elk" }},
		{"wrong best cost", func(b *record) { b.Exceptions[0].BestCost++ }},
		{"negative crossings", func(b *record) { b.Exceptions[0].ELK.Crossings = -1 }},
		{"not an exception", func(b *record) { b.Exceptions[0].Ours.Cost = 120 }},
		{"empty path", func(b *record) { b.Exceptions[0].Path = "" }},
		{"duplicate path", func(b *record) { b.Exceptions = append(b.Exceptions, entry) }},
		{"excess cost", func(b *record) { b.Cost = 120 }},
	} {
		t.Run(tc.name, func(t *testing.T) {
			b := record{Schema: 2, Fixtures: 2, Crossings: 4, Cost: 242, Exceptions: []exception{entry}}
			if tc.edit != nil {
				tc.edit(&b)
			}
			old, err := encodeRecord(b)
			if err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(recordPath, old, 0o600); err != nil {
				t.Fatal(err)
			}
			ok, err := checkRecord(false, computed, data, io.Discard)
			want := tc.edit == nil
			if ok != want || (err == nil) != want {
				t.Fatalf("quality record accepted=%t, error=%v, want accepted=%t", ok, err, want)
			}
		})
	}
}

func TestRecordJSON(t *testing.T) {
	f := fixture{Path: "corpus/a&b.mmd", Ours: metric{Crossings: 2, Cost: 121}, Dagre: metric{Crossings: 1, Cost: 100}, ELK: metric{Crossings: 3, Cost: 110}}
	g := fixture{Path: "corpus/c.mmd", Ours: metric{Crossings: 1, Cost: 100}, Dagre: metric{Cost: 100}, ELK: metric{Cost: 100}}
	for _, tc := range []struct {
		name     string
		fixtures []fixture
		want     string
	}{
		{"empty", nil, "{\"schema\":2,\"fixtures\":0,\"crossings\":0,\"soft_cost\":0,\"exceptions\":[]}\n"},
		{"totals over every fixture", []fixture{f, g}, "{\"schema\":2,\"fixtures\":2,\"crossings\":3,\"soft_cost\":221,\"exceptions\":[{\"path\":\"corpus/a&b.mmd\",\"best\":\"dagre\",\"best_soft_cost\":100,\"ours\":{\"crossings\":2,\"soft_cost\":121},\"dagre\":{\"crossings\":1,\"soft_cost\":100},\"elk\":{\"crossings\":3,\"soft_cost\":110}}]}\n"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, got, err := measureRecord(tc.fixtures)
			if err != nil {
				t.Fatal(err)
			}
			if string(got) != tc.want {
				t.Errorf("got %s want %s", got, tc.want)
			}
		})
	}
}

func TestRecordSort(t *testing.T) {
	b, _, err := measureRecord([]fixture{{Path: "z", Ours: metric{Cost: 1}}, {Path: "a", Ours: metric{Cost: 1}}})
	if err != nil {
		t.Fatal(err)
	}
	if b.Exceptions[0].Path != "a" || b.Exceptions[1].Path != "z" {
		t.Fatalf("unsorted: %+v", b.Exceptions)
	}
}

func TestRegressions(t *testing.T) {
	committed := record{Schema: 2, Fixtures: 2, Crossings: 5, Cost: 100, Exceptions: []exception{{Path: "a"}}}
	for _, tc := range []struct {
		name     string
		edit     func(*record)
		problems int
	}{
		{"unchanged", func(*record) {}, 0},
		{"improved", func(b *record) { b.Crossings, b.Cost, b.Exceptions = 4, 90, nil }, 0},
		{"more crossings", func(b *record) { b.Crossings = 6 }, 1},
		{"higher soft cost", func(b *record) { b.Cost = 101 }, 1},
		{"new exception", func(b *record) { b.Exceptions = []exception{{Path: "a"}, {Path: "b"}} }, 1},
		{"fixture set changed", func(b *record) { b.Fixtures = 3 }, 1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			computed := committed
			computed.Exceptions = slices.Clone(committed.Exceptions)
			tc.edit(&computed)
			if got := regressions(committed, computed); len(got) != tc.problems {
				t.Errorf("problems = %q, want %d", got, tc.problems)
			}
		})
	}
}

func TestGateTotals(t *testing.T) {
	for _, tc := range []struct {
		name string
		f    fixture
		want [4]bool
	}{
		{"equal", fixture{Ours: metric{HardOK: true, Cost: 10, Crossings: 2}, Dagre: metric{Cost: 10, Crossings: 2}, ELK: metric{Cost: 10, Crossings: 2}}, [4]bool{true, true, true, true}},
		{"elk worse", fixture{Ours: metric{Cost: 11, Crossings: 2}, Dagre: metric{Cost: 12, Crossings: 3}, ELK: metric{Cost: 10, Crossings: 1}}, [4]bool{false, false, false, true}},
	} {
		if got := evaluate([]fixture{tc.f}); got != tc.want {
			t.Errorf("%s got %v want %v", tc.name, got, tc.want)
		}
	}
}

func TestMetricValidation(t *testing.T) {
	valid := `{"schema":1,"hard_ok":false,"nodes":0,"mean_node_extent":1,"crossings":0,"bends":0,"against_flow_edges":0,"total_route_length":0,"canvas_area":0,"soft_cost":0}`
	if _, err := decodeMetric([]byte(valid)); err != nil {
		t.Fatal(err)
	}
	for _, bad := range []string{`{}`, strings.Replace(valid, `"soft_cost":0`, `"soft_cost":null`, 1), strings.Replace(valid, `"soft_cost":0`, `"soft_cost":-1`, 1), valid + valid} {
		if _, err := decodeMetric([]byte(bad)); err == nil {
			t.Errorf("accepted %s", bad)
		}
	}
}

func TestCostTermsSumAndLargestExcess(t *testing.T) {
	parallelBundle := fixture{
		Path: "corpus/flowchart/mermaid-rs-renderer/benches~fixtures~flowchart_parallel_edges_bundle.mmd",
		Ours: metric{
			Schema: 1, HardOK: true, Nodes: 5, Mean: 5020,
			Crossings: 0, Bends: 74, Against: 3, Length: 522838, Area: 2220190016, Cost: 284,
		},
		Dagre: metric{
			Schema: 1, HardOK: true, Nodes: 5, Mean: 5020,
			Crossings: 0, Bends: 18, Against: 3, Length: 316260, Area: 882034800, Cost: 121,
		},
		ELK: metric{
			Schema: 1, HardOK: true, Nodes: 5, Mean: 5020,
			Crossings: 0, Bends: 52, Against: 3, Length: 496980, Area: 1400000000, Cost: 229,
		},
	}
	parallelStack := fixture{
		Path: "corpus/flowchart/mermaid-rs-renderer/benches~fixtures~flowchart_parallel_label_stack.mmd",
		Ours: metric{
			Schema: 1, HardOK: true, Nodes: 6, Mean: 3839,
			Crossings: 0, Bends: 62, Against: 2, Length: 391698, Area: 1803553664, Cost: 256,
		},
		Dagre: metric{
			Schema: 1, HardOK: true, Nodes: 6, Mean: 3839,
			Crossings: 3, Bends: 16, Against: 2, Length: 299442, Area: 796000000, Cost: 159,
		},
		ELK: metric{
			Schema: 1, HardOK: true, Nodes: 6, Mean: 3839,
			Crossings: 6, Bends: 50, Against: 2, Length: 368544, Area: 1200000000, Cost: 279,
		},
	}

	for _, f := range []fixture{parallelBundle, parallelStack} {
		for _, m := range []metric{f.Ours, f.Dagre, f.ELK} {
			terms := decomposeCost(m)
			if terms.Total != m.Cost {
				t.Fatalf("%s: decomposed sum %d != soft_cost %d (%+v)", f.Path, terms.Total, m.Cost, terms)
			}
		}
		_, best := bestBaseline(f)
		diff, largestName, largestVal := diffCostTerms(f.Ours, best)
		if diff.Total != f.Ours.Cost-best.Cost {
			t.Fatalf("%s: diff total %d != %d", f.Path, diff.Total, f.Ours.Cost-best.Cost)
		}
		if largestName != "bends" || largestVal <= 0 {
			t.Fatalf("%s: expected bends as largest excess, got %s (%d)", f.Path, largestName, largestVal)
		}
	}

	var report bytes.Buffer
	checks := evaluate([]fixture{parallelBundle, parallelStack})
	if err := printReport(&report, []fixture{parallelBundle, parallelStack}, checks, true); err != nil {
		t.Fatal(err)
	}
	text := report.String()
	if !strings.Contains(text, "largest_excess=bends(+112)") || !strings.Contains(text, "largest_excess=bends(+92)") {
		t.Fatalf("expected per-term summary with bends excess for both fixtures:\n%s", text)
	}
}

func TestSharedExceptionCrossingExchangeSurfaced(t *testing.T) {
	writeFixtureVerdicts(t, map[string]fixtureVerdict{})
	base := record{
		Schema:    2,
		Fixtures:  2,
		Crossings: 6,
		Cost:      300,
		Exceptions: []exception{
			{Path: "corpus/a.mmd", Best: "dagre", BestCost: 100, Ours: score{2, 150}, Dagre: score{0, 100}, ELK: score{1, 110}},
			{Path: "corpus/b.mmd", Best: "dagre", BestCost: 100, Ours: score{4, 150}, Dagre: score{0, 100}, ELK: score{1, 110}},
		},
	}
	baseBytes, err := encodeRecord(base)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(recordPath, baseBytes, 0o600); err != nil {
		t.Fatal(err)
	}

	// Add 2 crossings to corpus/a.mmd and remove 2 crossings from corpus/b.mmd; aggregate stays 6 / 300.
	cand := record{
		Schema:    2,
		Fixtures:  2,
		Crossings: 6,
		Cost:      300,
		Exceptions: []exception{
			{Path: "corpus/a.mmd", Best: "dagre", BestCost: 100, Ours: score{4, 170}, Dagre: score{0, 100}, ELK: score{1, 110}},
			{Path: "corpus/b.mmd", Best: "dagre", BestCost: 100, Ours: score{2, 130}, Dagre: score{0, 100}, ELK: score{1, 110}},
		},
	}
	candBytes, err := encodeRecord(cand)
	if err != nil {
		t.Fatal(err)
	}

	var stderr strings.Builder
	ok, err := checkRecord(false, cand, candBytes, &stderr)
	if err != nil || !ok {
		t.Fatalf("expected aggregate gate to pass: ok=%t err=%v", ok, err)
	}
	out := stderr.String()
	if !strings.Contains(out, "corpus/a.mmd: crossings 2 -> 4 (+2)") ||
		!strings.Contains(out, "corpus/b.mmd: crossings 4 -> 2 (-2)") ||
		!strings.Contains(out, "reviewer decision required") {
		t.Fatalf("expected both paths and reviewer-decision warning in stderr:\n%s", out)
	}
}

func writeQualityComparisonRoot(t *testing.T, content string, withDumps bool) string {
	t.Helper()
	root := t.TempDir()
	dirs := []string{"corpus", "tools/upstream-oracle"}
	if withDumps {
		dirs = append(dirs, "corpus/.cache/quality/corpus")
	}
	for _, dir := range dirs {
		if err := os.MkdirAll(filepath.Join(root, dir), 0o700); err != nil {
			t.Fatal(err)
		}
	}
	files := map[string]string{
		"corpus/verdicts.json":               `{"corpus/a.mmd":{"accept":true,"kind":"flowchart"}}` + "\n",
		"corpus/a.mmd":                       content,
		"tools/upstream-oracle/package.json": `{"dependencies":{"@dagrejs/dagre":"3.1.3","elkjs":"0.12.1"}}` + "\n",
	}
	if withDumps {
		files["corpus/.cache/quality/corpus/a.mmd.dagre.json"] = "{}\n"
		files["corpus/.cache/quality/corpus/a.mmd.elk.json"] = "{}\n"
	}
	for name, body := range files {
		if err := os.WriteFile(filepath.Join(root, name), []byte(body), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	return root
}

func TestBaseComparisonReadsBaseCheckoutInputs(t *testing.T) {
	metric := `{"schema":1,"hard_ok":true,"nodes":1,"mean_node_extent":1,"crossings":0,"bends":0,"against_flow_edges":0,"total_route_length":0,"canvas_area":0,"soft_cost":0}` + "\n"
	candidate := writeQualityComparisonRoot(t, "flowchart LR\n  A --> B\n", true)
	base := writeQualityComparisonRoot(t, "flowchart LR\n  A --> C\n", false)
	emd := filepath.Join(t.TempDir(), "emd-fake")
	script := "#!/bin/sh\nlast=\"\"\nfor arg in \"$@\"; do last=\"$arg\"; done\ntest -f \"$last\"\nprintf '%s\\n' '" + metric[:len(metric)-1] + "'\n"
	if err := os.WriteFile(emd, []byte(script), 0o700); err != nil {
		t.Fatal(err)
	}
	cwd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	if err := os.Chdir(candidate); err != nil {
		t.Fatal(err)
	}
	defer func() {
		if err := os.Chdir(cwd); err != nil {
			t.Errorf("restore working directory: %v", err)
		}
	}()

	var out, errOut strings.Builder
	code := execute([]string{"-emd", emd, "-base-emd", emd, "-base-root", base, "-write", "-jobs", "1"}, &out, &errOut)
	if code != 0 || !strings.Contains(errOut.String(), "corpus/a.mmd [input changed]") {
		t.Fatalf("execute=%d, expected base input edit in stderr:\nstderr:\n%s\nstdout:\n%s", code, errOut.String(), out.String())
	}
}

func TestCompareBaseCandidateDistinguishesChangedInputs(t *testing.T) {
	refs := map[string]string{"@dagrejs/dagre": "3.1.3", "elkjs": "0.12.1"}
	base := []fixture{
		{Path: "corpus/same.mmd", Ours: metric{Crossings: 1, Cost: 100}},
		{Path: "corpus/edited.mmd", Ours: metric{Crossings: 1, Cost: 100}},
	}
	cand := []fixture{
		{Path: "corpus/same.mmd", Ours: metric{Crossings: 3, Cost: 120}},
		{Path: "corpus/edited.mmd", Ours: metric{Crossings: 0, Cost: 80}},
	}
	baseHashes := map[string]string{"corpus/same.mmd": "h1", "corpus/edited.mmd": "h2"}
	candHashes := map[string]string{"corpus/same.mmd": "h1", "corpus/edited.mmd": "h2-modified"}

	lines, err := compareBaseCandidate(base, cand, baseHashes, candHashes, refs, refs)
	if err != nil {
		t.Fatal(err)
	}
	joined := strings.Join(lines, "\n")
	if !strings.Contains(joined, "corpus/same.mmd [layout changed]") ||
		!strings.Contains(joined, "soft_cost 100 -> 120 (+20)") ||
		!strings.Contains(joined, "reviewer decision required") ||
		!strings.Contains(joined, "corpus/edited.mmd [input changed]") {
		t.Fatalf("unexpected comparison output:\n%s", joined)
	}

	badRefs := map[string]string{"@dagrejs/dagre": "3.1.3", "elkjs": "0.13.0"}
	if _, err := compareBaseCandidate(base, cand, baseHashes, candHashes, refs, badRefs); err == nil {
		t.Fatal("expected error on mismatched reference engine version")
	}
}
