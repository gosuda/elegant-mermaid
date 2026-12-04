package lint

import (
	"maps"
	"slices"
	"strings"

	"github.com/gosuda/elegant-mermaid/internal/diag"
)

type ruleFunc func(a *Analysis, row Row) []diag.Diagnostic

var ruleTable = buildRuleTable()

func buildRuleTable() map[string]ruleFunc {
	table := map[string]ruleFunc{}
	maps.Copy(table, commonRules())
	maps.Copy(table, flowchartRules())
	for _, binding := range []struct {
		kind  string
		codes []string
		run   ruleFunc
	}{
		{"class", classRuleNames, classRuleDiagnostics},
		{"state", stateRuleNames, stateRuleDiagnostics},
		{"er", erRuleNames, erRuleDiagnostics},
		{"requirement", requirementRuleNames, requirementRuleDiagnostics},
		{"c4", c4RuleNames, c4RuleDiagnostics},
		{"usecase", usecaseRuleNames, usecaseRuleDiagnostics},
		{"agentflow", agentflowRuleNames, agentflowRuleDiagnostics},
		{"xychart", xychartRuleNames, xychartRuleDiagnostics},
		{"timeline", timelineRuleNames, timelineRuleDiagnostics},
		{"eventmodeling", eventmodelingRuleNames, eventmodelingRuleDiagnostics},
		{"packet", packetRuleNames, packetRuleDiagnostics},
		{"radar", radarRuleNames, radarRuleDiagnostics},
		{"sequence", sequenceRuleNames, sequenceRuleDiagnostics},
		{"gitgraph", gitgraphRuleNames, gitgraphRuleDiagnostics},
		{"mindmap", mindmapRuleNames, mindmapRuleDiagnostics},
		{"block", blockRuleNames, blockRuleDiagnostics},
		{"treeview", treeviewRuleNames, treeviewRuleDiagnostics},
		{"ishikawa", ishikawaRuleNames, ishikawaRuleDiagnostics},
		{"kanban", kanbanRuleNames, kanbanRuleDiagnostics},
		{"architecture", architectureRuleNames, architectureRuleDiagnostics},
		{"treemap", treemapRuleNames, treemapRuleDiagnostics},
		{"sankey", sankeyRuleNames, sankeyRuleDiagnostics},
		{"gantt", ganttRuleNames, ganttRuleDiagnostics},
		{"quadrant", quadrantRuleNames, quadrantRuleDiagnostics},
		{"wardley", wardleyRuleNames, wardleyRuleDiagnostics},
		{"pie", pieRuleNames, pieRuleDiagnostics},
		{"venn", vennRuleNames, vennRuleDiagnostics},
		{"journey", journeyRuleNames, journeyRuleDiagnostics},
	} {
		for _, code := range binding.codes {
			kind, run := binding.kind, binding.run
			table[kind+"/"+code] = func(a *Analysis, row Row) []diag.Diagnostic {
				if a.Block.Kind != kind {
					return nil
				}
				return run(a, row)
			}
		}
	}
	return table
}

type Result struct {
	Syntax []diag.Diagnostic
	Lint   []diag.Diagnostic
}

func (r Result) All() []diag.Diagnostic {
	out := make([]diag.Diagnostic, 0, len(r.Syntax)+len(r.Lint))
	out = append(out, r.Syntax...)
	out = append(out, r.Lint...)
	diag.Sort(out)
	return out
}

type FileScope struct {
	Directives []Directive
	Used       []bool
}

func NewFileScope(dirs []Directive) *FileScope {
	return &FileScope{Directives: dirs, Used: make([]bool, len(dirs))}
}

func Run(a *Analysis, cfg Config) Result {
	return RunWith(a, cfg, nil)
}

func RunWith(a *Analysis, cfg Config, file *FileScope) Result {
	rules := cfg.Rules()
	dirs, finds := parseBlockDirectives(a.Source, a.BodyStart)
	s := newSuppressor(dirs, file)
	syntax := s.filter(a.Syntax)
	linted := s.filter(runRules(a, rules))
	metas := newMetaSet(rules)
	linted = append(linted, metas.report(finds)...)
	linted = append(linted, metas.report(unusedFindings(dirs, s.blockUsed))...)
	diag.Sort(syntax)
	diag.Sort(linted)
	return Result{Syntax: syntax, Lint: linted}
}

func runRules(a *Analysis, rules []Rule) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, rule := range rules {
		fn, ok := ruleTable[rule.Row.Code]
		if !ok {
			continue
		}
		for _, d := range fn(a, rule.Row) {
			d.Severity = rule.Severity
			out = append(out, d)
		}
	}
	keepCausalFixes(a.Source, a.Syntax, out)
	return out
}

type suppressor struct {
	block     []Directive
	blockUsed []bool
	file      *FileScope
}

func newSuppressor(dirs []Directive, file *FileScope) *suppressor {
	return &suppressor{block: dirs, blockUsed: make([]bool, len(dirs)), file: file}
}

func (s *suppressor) filter(ds []diag.Diagnostic) []diag.Diagnostic {
	kept := make([]diag.Diagnostic, 0, len(ds))
	for _, d := range ds {
		if !s.covers(d) {
			kept = append(kept, d)
		}
	}
	return kept
}

func (s *suppressor) covers(d diag.Diagnostic) bool {
	if !suppressibleCode(d.Code) {
		return false
	}
	code := canonical(d.Code)
	hit := markCovering(s.block, s.blockUsed, code, d.Span.Start)
	if s.file != nil && markCovering(s.file.Directives, s.file.Used, code, d.Span.Start) {
		hit = true
	}
	return hit
}

func markCovering(dirs []Directive, used []bool, code string, at int) bool {
	hit := false
	for i := range dirs {
		if dirs[i].covers(code, at) {
			used[i] = true
			hit = true
		}
	}
	return hit
}

func (d *Directive) covers(code string, at int) bool {
	return slices.ContainsFunc(d.scopes, func(s codeScope) bool {
		return s.code == code && at >= s.start && at < s.end
	})
}

func unusedFindings(dirs []Directive, used []bool) []finding {
	var finds []finding
	for i := range dirs {
		if used[i] || dirs[i].Kind == Enable || len(dirs[i].Names) == 0 {
			continue
		}
		finds = append(finds, finding{code: codeUnused, value: strings.Join(dirs[i].Names, ", "), span: dirs[i].Span})
	}
	return finds
}

type metaSet struct {
	rules map[string]Rule
}

func newMetaSet(rules []Rule) metaSet {
	set := metaSet{rules: map[string]Rule{}}
	for _, rule := range rules {
		if metaRow(rule.Row) {
			set.rules[rule.Row.Code] = rule
		}
	}
	return set
}

func (m metaSet) report(finds []finding) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, f := range finds {
		rule, ok := m.rules[f.code]
		if !ok {
			continue
		}
		d := diagnostic(rule.Row, fill(rule.Row, f.value), f.span)
		d.Severity = rule.Severity
		out = append(out, d)
	}
	return out
}
