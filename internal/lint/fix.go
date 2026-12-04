package lint

import (
	"bytes"
	"cmp"
	"slices"
	"strings"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	"github.com/gosuda/elegant-mermaid/internal/layout"
)

const (
	maxPasses      = 10
	maxCausalBytes = 2 << 20
)

type analyzeFunc func(src []byte, cfg Config) ([]byte, []diag.Diagnostic)

func ApplyFixes(src []byte, cfg Config, limit diag.FixSafety) ([]byte, int) {
	return applyFixes(src, cfg, limit, analyzeSource)
}

func analyzeSource(src []byte, cfg Config) ([]byte, []diag.Diagnostic) {
	a := Analyze(src)
	return a.Source, Run(a, cfg).All()
}

func applyFixes(src []byte, cfg Config, limit diag.FixSafety, analyze analyzeFunc) ([]byte, int) {
	text, ds := analyze(src, cfg)
	text = slices.Clone(text)
	applied := 0
	for range maxPasses {
		kept := dropOverlaps(chooseFixes(ds, limit, len(text)))
		if len(kept) == 0 {
			break
		}
		edits := sortedEdits(kept)
		next := splice(text, edits)
		if bytes.Equal(next, text) {
			break
		}
		nextText, nextDs := analyze(next, cfg)
		if introducesError(ds, nextDs, edits) {
			break
		}
		text, ds, applied = slices.Clone(nextText), nextDs, applied+len(kept)
	}
	return text, applied
}

type edit struct {
	start int
	end   int
	text  string
	seq   int
}

type chosenFix struct {
	edits []edit
}

func compareEdits(a, b edit) int {
	return cmp.Or(cmp.Compare(a.start, b.start), cmp.Compare(a.end, b.end), cmp.Compare(a.seq, b.seq))
}

func chooseFixes(ds []diag.Diagnostic, limit diag.FixSafety, size int) []chosenFix {
	var chosen []chosenFix
	for i := range ds {
		fix, ok := firstWithin(ds[i].Fixes, limit)
		if !ok {
			continue
		}
		if edits, valid := fixEdits(fix, len(chosen), size); valid {
			chosen = append(chosen, chosenFix{edits: edits})
		}
	}
	return chosen
}

func firstWithin(fixes []diag.Fix, limit diag.FixSafety) (diag.Fix, bool) {
	for _, f := range fixes {
		if f.Safety <= limit {
			return f, true
		}
	}
	return diag.Fix{}, false
}

func fixEdits(fix diag.Fix, seq, size int) ([]edit, bool) {
	if len(fix.Edits) == 0 {
		return nil, false
	}
	edits := make([]edit, len(fix.Edits))
	for i, e := range fix.Edits {
		if e.Span.Start < 0 || e.Span.Start > e.Span.End || e.Span.End > size {
			return nil, false
		}
		edits[i] = edit{start: e.Span.Start, end: e.Span.End, text: e.NewText, seq: seq}
	}
	slices.SortStableFunc(edits, compareEdits)
	return edits, !selfOverlapping(edits)
}

func selfOverlapping(edits []edit) bool {
	for i := 1; i < len(edits); i++ {
		if conflicts(edits[i-1], edits[i]) {
			return true
		}
	}
	return false
}

func conflicts(a, b edit) bool {
	if compareEdits(a, b) > 0 {
		a, b = b, a
	}
	return b.start < a.end
}

func dropOverlaps(fixes []chosenFix) []chosenFix {
	ordered := slices.Clone(fixes)
	slices.SortStableFunc(ordered, func(a, b chosenFix) int {
		return compareEdits(a.edits[0], b.edits[0])
	})
	var kept []chosenFix
	for _, f := range ordered {
		if !clashes(kept, f) {
			kept = append(kept, f)
		}
	}
	return kept
}

func clashes(kept []chosenFix, f chosenFix) bool {
	for _, k := range kept {
		for _, a := range k.edits {
			if slices.ContainsFunc(f.edits, func(b edit) bool { return conflicts(a, b) }) {
				return true
			}
		}
	}
	return false
}

func sortedEdits(fixes []chosenFix) []edit {
	var all []edit
	for _, f := range fixes {
		all = append(all, f.edits...)
	}
	slices.SortStableFunc(all, compareEdits)
	return all
}

func splice(text []byte, edits []edit) []byte {
	out := make([]byte, 0, len(text))
	pos := 0
	for _, e := range edits {
		out = append(out, text[pos:e.start]...)
		out = append(out, e.text...)
		pos = e.end
	}
	return append(out, text[pos:]...)
}

func shiftOffset(edits []edit, offset int) int {
	delta := 0
	for _, e := range edits {
		switch {
		case e.end <= offset:
			delta += len(e.text) - (e.end - e.start)
		case e.start <= offset:
			return e.start + delta
		default:
			return offset + delta
		}
	}
	return offset + delta
}

type errorKey struct {
	code  string
	start int
}

func errorCounts(ds []diag.Diagnostic, at func(int) int) map[errorKey]int {
	counts := map[errorKey]int{}
	for i := range ds {
		if ds[i].Severity == diag.SeverityError {
			counts[errorKey{code: ds[i].Code, start: at(ds[i].Span.Start)}]++
		}
	}
	return counts
}

func introducesError(before, after []diag.Diagnostic, applied []edit) bool {
	was := errorCounts(before, func(offset int) int { return shiftOffset(applied, offset) })
	for key, n := range errorCounts(after, func(offset int) int { return offset }) {
		if n > was[key] {
			return true
		}
	}
	return false
}

func countAtLeast(ds []diag.Diagnostic, threshold diag.Severity) int {
	n := 0
	for _, d := range ds {
		if d.Severity <= threshold {
			n++
		}
	}
	return n
}

type causalCheck struct {
	src         []byte
	syntax      []diag.Diagnostic
	errs        int
	parsed      map[string][]diag.Diagnostic
	parsedBytes int
}

type fixedErrors struct {
	count int
	clean bool
}

type fixRef struct {
	diag int
	fix  int
}

type groupKey struct {
	code string
	line int
}

func keepCausalFixes(src []byte, syntax, ds []diag.Diagnostic) {
	errs := countAtLeast(syntax, diag.SeverityError)
	if errs == 0 {
		return
	}
	c := &causalCheck{src: src, syntax: syntax, errs: errs, parsed: map[string][]diag.Diagnostic{}}
	keep := make([][]bool, len(ds))
	for i := range ds {
		keep[i] = make([]bool, len(ds[i].Fixes))
		for k, f := range ds[i].Fixes {
			keep[i][k] = f.Safety != diag.FixSafe
		}
	}
	for _, group := range fixGroups(src, ds) {
		verdicts, checked := c.groupVerdicts(ds, group)
		for n, ref := range group {
			keep[ref.diag][ref.fix] = checked && verdicts[n]
		}
	}
	for i := range ds {
		if slices.Contains(keep[i], false) {
			ds[i].Fixes = keptFixes(ds[i].Fixes, keep[i])
		}
	}
}

func keptFixes(fixes []diag.Fix, keep []bool) []diag.Fix {
	var kept []diag.Fix
	for k, f := range fixes {
		if keep[k] {
			kept = append(kept, f)
		}
	}
	return kept
}

func outputOrder(ds []diag.Diagnostic) []int {
	order := make([]int, len(ds))
	for i := range order {
		order[i] = i
	}
	slices.SortStableFunc(order, func(a, b int) int {
		return cmp.Or(cmp.Compare(ds[a].Span.Start, ds[b].Span.Start), strings.Compare(ds[a].Code, ds[b].Code))
	})
	return order
}

func fixGroups(src []byte, ds []diag.Diagnostic) [][]fixRef {
	var groups [][]fixRef
	index := map[groupKey]int{}
	for _, i := range outputOrder(ds) {
		for k, f := range ds[i].Fixes {
			at, ok := firstEditStart(f)
			if f.Safety != diag.FixSafe || !ok || at < 0 || at > len(src) {
				continue
			}
			lineStart, _ := lineAround(src, at)
			key := groupKey{code: ds[i].Code, line: lineStart}
			g, seen := index[key]
			if !seen {
				g = len(groups)
				index[key] = g
				groups = append(groups, nil)
			}
			groups[g] = append(groups[g], fixRef{diag: i, fix: k})
		}
	}
	return groups
}

func firstEditStart(f diag.Fix) (int, bool) {
	if len(f.Edits) == 0 {
		return 0, false
	}
	start := f.Edits[0].Span.Start
	for _, e := range f.Edits[1:] {
		start = min(start, e.Span.Start)
	}
	return start, true
}

func peerFixes(src []byte, ds []diag.Diagnostic, i int, f diag.Fix) []diag.Fix {
	at, ok := firstEditStart(f)
	if !ok || at < 0 || at > len(src) {
		return nil
	}
	lineStart, lineEnd := lineAround(src, at)
	var peers []diag.Fix
	for j := range ds {
		g, _ := firstWithin(ds[j].Fixes, diag.FixSafe)
		start, has := firstEditStart(g)
		if j != i && ds[j].Code == ds[i].Code && has && start >= lineStart && start <= lineEnd {
			peers = append(peers, g)
		}
	}
	return peers
}

func (c *causalCheck) groupVerdicts(ds []diag.Diagnostic, group []fixRef) ([]bool, bool) {
	verdicts := make([]bool, len(group))
	for n, ref := range group {
		causal, checked := c.causes(ds, ref.diag, ds[ref.diag].Fixes[ref.fix])
		if !checked {
			return nil, false
		}
		verdicts[n] = causal
	}
	return verdicts, true
}

func (c *causalCheck) causes(ds []diag.Diagnostic, i int, f diag.Fix) (bool, bool) {
	peers := peerFixes(c.src, ds, i, f)
	with, checked := c.errorsAfter(append(peers, f))
	if !checked {
		return false, false
	}
	if !with.clean || with.count >= c.errs {
		return false, true
	}
	without, checked := c.errorsAfter(peers)
	return with.count < without.count, checked
}

func (c *causalCheck) errorsAfter(fixes []diag.Fix) (fixedErrors, bool) {
	if len(fixes) == 0 {
		return fixedErrors{count: c.errs, clean: true}, true
	}
	var edits []edit
	for seq, f := range fixes {
		more, valid := fixEdits(f, seq, len(c.src))
		if !valid {
			return fixedErrors{}, true
		}
		edits = append(edits, more...)
	}
	slices.SortStableFunc(edits, compareEdits)
	if selfOverlapping(edits) {
		return fixedErrors{}, true
	}
	after, parsed := c.parse(splice(c.src, edits))
	if !parsed {
		return fixedErrors{}, false
	}
	return fixedErrors{count: countAtLeast(after, diag.SeverityError), clean: !introducesError(c.syntax, after, edits)}, true
}

func (c *causalCheck) parse(text []byte) ([]diag.Diagnostic, bool) {
	if after, ok := c.parsed[string(text)]; ok {
		return after, true
	}
	if c.parsedBytes+len(text) > maxCausalBytes {
		return nil, false
	}
	c.parsedBytes += len(text)
	after := layout.ParseDiagram(text).Diagnostics
	c.parsed[string(text)] = after
	return after, true
}
