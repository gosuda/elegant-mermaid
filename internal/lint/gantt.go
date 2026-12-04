package lint

import (
	"slices"
	"strings"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	model "github.com/gosuda/elegant-mermaid/internal/model/gantt"
	"github.com/gosuda/elegant-mermaid/internal/source"
)

func ganttRule(m *model.Model, header source.Span, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	switch row.Code {
	case "gantt/duplicate-task-id":
		out = ganttDuplicateTasks(m, row)
	case "gantt/undefined-dependency":
		ids := map[string]bool{}
		for _, task := range m.Tasks {
			ids[task.ID] = true
		}
		for _, task := range m.Tasks {
			out = appendGanttDependencies(out, task.Start, ids, row)
			out = appendGanttDependencies(out, task.End, ids, row)
		}
	case "gantt/empty-section":
		out = ganttEmptySections(m, row)
	case "gantt/date-format-mismatch":
		out = ganttForeignDates(m, row)
	case "gantt/missing-date-format":
		out = ganttMissingDateFormat(m, header, row)
	case "gantt/minute-duration":
		out = ganttMinuteDurations(m, row)
	case "gantt/unknown-calendar-entry":
		out = ganttCalendarEntries(m, row)
	case "gantt/weekend-without-excludes":
		if m.WeekendSet && !slices.Contains(m.Excludes, "weekends") {
			out = append(out, diagnostic(row, row.Summary, m.WeekendSpan))
		}
	case "gantt/click-unknown-task":
		out = ganttClickTasks(m, row)
	}
	for i := range out {
		out[i].Help = row.Help
	}
	return out
}

func ganttDuplicateTasks(m *model.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	seen := map[string]bool{}
	for _, task := range m.Tasks {
		if task.Generated {
			continue
		}
		if seen[task.ID] {
			out = append(out, diagnostic(row, row.Summary, task.DataSpan))
		}
		seen[task.ID] = true
	}
	return out
}

func ganttEmptySections(m *model.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	occupied := make([]bool, len(m.Sections))
	for _, task := range m.Tasks {
		if task.Section >= 0 && task.Section < len(occupied) {
			occupied[task.Section] = true
		}
	}
	for i, section := range m.Sections {
		if !occupied[i] {
			out = append(out, diagnostic(row, row.Summary, section.Span))
		}
	}
	return out
}

func appendGanttDependencies(out []diag.Diagnostic, operand model.Operand, ids map[string]bool, row Row) []diag.Diagnostic {
	words := strings.Fields(operand.Text)
	if len(words) <= 1 || (words[0] != "after" && words[0] != "until") {
		return out
	}
	for _, id := range words[1:] {
		if !ids[id] {
			out = append(out, diagnostic(row, row.Summary, operand.Span))
		}
	}
	return out
}

func ganttForeignDates(m *model.Model, row Row) []diag.Diagnostic {
	format := m.DateFormatText()
	if format == "" {
		return nil
	}
	var out []diag.Diagnostic
	for _, task := range m.Tasks {
		for _, operand := range [...]model.Operand{task.Start, task.End} {
			if m.ForeignDate(operand.Text) {
				out = append(out, diagnostic(row, "date "+operand.Text+" does not match dateFormat "+format, operand.Span))
			}
		}
	}
	return out
}

func ganttMissingDateFormat(m *model.Model, header source.Span, row Row) []diag.Diagnostic {
	if m.DateFormatText() != "" {
		return nil
	}
	for _, task := range m.Tasks {
		if m.ForeignDate(task.Start.Text) || m.ForeignDate(task.End.Text) {
			return []diag.Diagnostic{diagnostic(row, row.Summary, header)}
		}
	}
	return nil
}

func ganttMinuteDurations(m *model.Model, row Row) []diag.Diagnostic {
	if m.ClockFormat() {
		return nil
	}
	var out []diag.Diagnostic
	for _, task := range m.Tasks {
		if unit, ok := model.DurationUnit(task.End.Text); ok && unit == "m" {
			out = append(out, diagnostic(row, "duration "+task.End.Text+" is in minutes", task.End.Span))
		}
	}
	return out
}

func ganttCalendarEntries(m *model.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, entry := range m.ExcludeEntries {
		if m.ExcludeSelectsNoDay(entry.Text) {
			out = append(out, diagnostic(row, "excludes entry "+entry.Text+" matches no day", entry.Span))
		}
	}
	for _, entry := range m.IncludeEntries {
		if m.IncludeSelectsNoDay(entry.Text) {
			out = append(out, diagnostic(row, "includes entry "+entry.Text+" matches no day", entry.Span))
		}
	}
	return out
}

func ganttClickTasks(m *model.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, click := range m.Clicks {
		exact := click.IDsSpan.End-click.IDsSpan.Start == len(click.IDs)
		at := 0
		for id := range strings.SplitSeq(click.IDs, ",") {
			span := click.IDsSpan
			if exact {
				span = source.Span{Start: click.IDsSpan.Start + at, End: click.IDsSpan.Start + at + len(id)}
			}
			at += len(id) + 1
			if message, unknown := ganttClickTarget(m, id, click.Span.Start); unknown {
				out = append(out, diagnostic(row, message, span))
			}
		}
	}
	return out
}

func ganttClickTarget(m *model.Model, id string, click int) (string, bool) {
	if id == "" {
		return "", false
	}
	later := false
	for _, task := range m.Tasks {
		if task.ID != id {
			continue
		}
		if task.Span.Start < click {
			return "", false
		}
		later = true
	}
	if later {
		return "click refers to task " + id + " before the task is declared", true
	}
	return "click refers to unknown task id " + id, true
}

var ganttRuleNames = []string{
	"duplicate-task-id", "undefined-dependency", "empty-section", "date-format-mismatch", "missing-date-format",
	"minute-duration", "unknown-calendar-entry", "weekend-without-excludes", "click-unknown-task",
}

func ganttRuleDiagnostics(a *Analysis, row Row) []diag.Diagnostic {
	a.parseKind()
	return ganttRule(a.ganttModel, a.Block.Header, row)
}
