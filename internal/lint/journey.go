package lint

import (
	"bytes"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	"github.com/gosuda/elegant-mermaid/internal/model/journey"
	"github.com/gosuda/elegant-mermaid/internal/source"
)

func journeyRules(m *journey.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	switch row.Code {
	case "journey/empty-section":
		return journeyEmptySections(m, row)
	case "journey/task-without-actor":
		for _, task := range m.Tasks {
			if task.WithoutActor {
				out = append(out, diagnostic(row, row.Summary, task.NameSpan))
			}
		}
	case "journey/no-tasks":
		if len(m.Tasks) == 0 {
			out = append(out, diagnostic(row, row.Summary, m.HeaderSpan))
		}
	}
	return out
}

func journeyEmptySections(m *journey.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	task := 0
	for _, section := range m.Sections {
		for task < len(m.Tasks) && m.Tasks[task].SectionSpan.Start < section.Span.Start {
			task++
		}
		if task == len(m.Tasks) || m.Tasks[task].SectionSpan != section.Span {
			out = append(out, diagnostic(row, row.Summary, section.Span))
		}
	}
	return out
}

type journeyTask struct {
	start, end, editStart, editEnd int
	data                           string
}

func journeyTaskColons(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, ln := range codeLines(b) {
		task, ok := journeyBareTask(b.Source, ln)
		if !ok {
			continue
		}
		if _, anchored := errorStartIn(b, task.editStart, ln.end+1); !anchored {
			continue
		}
		d := diagnostic(row, row.Summary, source.Span{Start: task.start, End: task.end})
		d.Fixes = []diag.Fix{safeFix("Insert the missing colons", replaceEdit(task.editStart, task.editEnd, task.data))}
		out = append(out, d)
	}
	return out
}

func journeyTaskName(src []byte, start, scoreStart int) (int, bool) {
	nameEnd := trimEnd(src, start, scoreStart)
	colonBefore := nameEnd > start && src[nameEnd-1] == ':'
	if colonBefore {
		nameEnd = trimEnd(src, start, nameEnd-1)
	}
	return nameEnd, colonBefore
}

func journeyTaskActors(src []byte, scoreEnd, end int) (int, bool) {
	actors := skipBlanks(src, scoreEnd, end)
	colonAfter := actors < end && src[actors] == ':'
	if colonAfter {
		actors = skipBlanks(src, actors+1, end)
	}
	return actors, colonAfter
}

func journeyTaskValid(src []byte, start, end, nameEnd, actors int, colonBefore, colonAfter bool) bool {
	if nameEnd == start {
		return false
	}
	if colonBefore && (colonAfter || actors == end) {
		return false
	}
	if bytes.IndexByte(src[start:nameEnd], ':') >= 0 {
		return false
	}
	return bytes.IndexByte(src[actors:end], ':') < 0
}

func journeyTaskData(src []byte, scoreStart, scoreEnd, actors, end, nameEnd int) journeyTask {
	data := ": " + string(src[scoreStart:scoreEnd])
	if actors < end {
		data += ": "
	}
	return journeyTask{start: 0, end: 0, editStart: nameEnd, editEnd: actors, data: data}
}

func journeyBareTask(src []byte, ln sourceLine) (journeyTask, bool) {
	start := skipBlanks(src, ln.start, ln.end)
	end := trimEnd(src, start, ln.end)
	scoreStart, scoreEnd, ok := journeyScore(src, start, end)
	if !ok {
		return journeyTask{}, false
	}
	if bytes.ContainsAny(src[start:end], "#;") {
		return journeyTask{}, false
	}
	nameEnd, colonBefore := journeyTaskName(src, start, scoreStart)
	actors, colonAfter := journeyTaskActors(src, scoreEnd, end)
	if !journeyTaskValid(src, start, end, nameEnd, actors, colonBefore, colonAfter) {
		return journeyTask{}, false
	}
	task := journeyTaskData(src, scoreStart, scoreEnd, actors, end, nameEnd)
	task.start, task.end = start, end
	return task, true
}

func journeyScore(src []byte, start, end int) (int, int, bool) {
	found, from, to := 0, 0, 0
	for at := start; at < end; {
		if isBlank(src[at]) || src[at] == ':' {
			at++
			continue
		}
		word := at
		for at < end && !isBlank(src[at]) && src[at] != ':' {
			at++
		}
		if allASCIIDigits(src[word:at]) {
			found, from, to = found+1, word, at
		}
	}
	return from, to, found == 1
}

func allASCIIDigits(text []byte) bool {
	for _, c := range text {
		if !isDecimalDigit(c) {
			return false
		}
	}
	return len(text) > 0
}

var journeyRuleNames = []string{"empty-section", "task-without-actor", "no-tasks", "task-colons-missing"}

func journeyRuleDiagnostics(a *Analysis, row Row) []diag.Diagnostic {
	if row.Code == "journey/task-colons-missing" {
		return journeyTaskColons(&a.Block, row)
	}
	a.parseKind()
	return journeyRules(a.journeyModel, row)
}
