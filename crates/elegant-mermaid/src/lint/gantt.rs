use crate::diag::Diagnostic;
use crate::r#gen::lintrules::LintRule;
use crate::model::gantt::{self, Model, Operand};
use crate::source::Span;
use std::collections::BTreeSet;

use super::common::row_diagnostic;

pub(crate) fn run(model: &Model, header: Span, row: &LintRule) -> Vec<Diagnostic> {
    match row.code {
        "gantt/duplicate-task-id" => duplicate_tasks(model, row),
        "gantt/undefined-dependency" => undefined_dependencies(model, row),
        "gantt/empty-section" => empty_sections(model, row),
        "gantt/date-format-mismatch" => foreign_dates(model, row),
        "gantt/missing-date-format" => missing_date_format(model, header, row),
        "gantt/minute-duration" => minute_durations(model, row),
        "gantt/unknown-calendar-entry" => calendar_entries(model, row),
        "gantt/weekend-without-excludes"
            if model.weekend_set && !model.excludes.iter().any(|e| e == "weekends") =>
        {
            vec![row_diagnostic(
                row,
                row.summary.to_owned(),
                model.weekend_span,
                Vec::new(),
            )]
        }
        "gantt/click-unknown-task" => click_tasks(model, row),
        _ => Vec::new(),
    }
}

fn duplicate_tasks(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let mut seen = BTreeSet::new();
    model
        .tasks
        .iter()
        .filter(|task| !task.generated && !seen.insert(task.id.as_str()))
        .map(|task| row_diagnostic(row, row.summary.to_owned(), task.data_span, Vec::new()))
        .collect()
}

fn undefined_dependencies(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let ids: BTreeSet<&str> = model.tasks.iter().map(|t| t.id.as_str()).collect();
    let mut out = Vec::new();
    for operand in model.tasks.iter().flat_map(|task| [&task.start, &task.end]) {
        let mut words = operand.text.split_whitespace();
        if matches!(words.next(), Some("after" | "until")) {
            for _ in words.filter(|id| !ids.contains(id)) {
                out.push(row_diagnostic(
                    row,
                    row.summary.to_owned(),
                    operand.span,
                    Vec::new(),
                ));
            }
        }
    }
    out
}

fn empty_sections(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let mut occupied = vec![false; model.sections.len()];
    for task in &model.tasks {
        if let Some(section) = task.section.and_then(|i| occupied.get_mut(i)) {
            *section = true;
        }
    }
    model
        .sections
        .iter()
        .zip(occupied)
        .filter(|(_, used)| !used)
        .map(|(section, _)| row_diagnostic(row, row.summary.to_owned(), section.span, Vec::new()))
        .collect()
}

fn foreign_dates(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let format = model.date_format_text();
    if format.is_empty() {
        return Vec::new();
    }
    model
        .tasks
        .iter()
        .flat_map(|task| [&task.start, &task.end])
        .filter(|operand| model.foreign_date(&operand.text))
        .map(|operand| {
            let message = format!("date {} does not match dateFormat {format}", operand.text);
            row_diagnostic(row, message, operand.span, Vec::new())
        })
        .collect()
}

fn missing_date_format(model: &Model, header: Span, row: &LintRule) -> Vec<Diagnostic> {
    let dated = model
        .tasks
        .iter()
        .any(|task| model.foreign_date(&task.start.text) || model.foreign_date(&task.end.text));
    if !model.date_format_text().is_empty() || !dated {
        return Vec::new();
    }
    vec![row_diagnostic(
        row,
        row.summary.to_owned(),
        header,
        Vec::new(),
    )]
}

fn minute_durations(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    if model.clock_format() {
        return Vec::new();
    }
    model
        .tasks
        .iter()
        .filter(|task| gantt::duration_unit(&task.end.text) == Some("m"))
        .map(|task| {
            let message = format!("duration {} is in minutes", task.end.text);
            row_diagnostic(row, message, task.end.span, Vec::new())
        })
        .collect()
}

fn calendar_entries(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let entry = |keyword: &str, entry: &Operand| {
        let message = format!("{keyword} entry {} matches no day", entry.text);
        row_diagnostic(row, message, entry.span, Vec::new())
    };
    let excludes = model
        .exclude_entries
        .iter()
        .filter(|e| model.exclude_selects_no_day(&e.text))
        .map(|e| entry("excludes", e));
    let includes = model
        .include_entries
        .iter()
        .filter(|e| model.include_selects_no_day(&e.text))
        .map(|e| entry("includes", e));
    excludes.chain(includes).collect()
}

fn click_tasks(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for click in &model.clicks {
        let exact = click.ids_span.end - click.ids_span.start == click.ids.len();
        let mut at = 0;
        for id in click.ids.split(',') {
            let span = if exact {
                Span {
                    start: click.ids_span.start + at,
                    end: click.ids_span.start + at + id.len(),
                }
            } else {
                click.ids_span
            };
            at += id.len() + 1;
            if let Some(message) = click_target(model, id, click.span.start) {
                out.push(row_diagnostic(row, message, span, Vec::new()));
            }
        }
    }
    out
}

fn click_target(model: &Model, id: &str, click: usize) -> Option<String> {
    if id.is_empty() {
        return None;
    }
    let mut later = false;
    for task in model.tasks.iter().filter(|task| task.id == id) {
        if task.span.start < click {
            return None;
        }
        later = true;
    }
    Some(if later {
        format!("click refers to task {id} before the task is declared")
    } else {
        format!("click refers to unknown task id {id}")
    })
}

#[cfg(test)]
mod tests {
    #[test]
    fn gantt_rules() {
        let cases = [
            (
                "gantt/duplicate-task-id",
                "A :a, 2024-01-01, 1d\nB :a, 2024-01-02, 1d",
                "A :a, 2024-01-01, 1d\nB :b, 2024-01-02, 1d",
            ),
            (
                "gantt/undefined-dependency",
                "A :a, after missing, 1d",
                "A :a, 2024-01-01, 1d\nB :b, after a, 1d",
            ),
            (
                "gantt/empty-section",
                "section Empty",
                "section Full\nA :a, 2024-01-01, 1d",
            ),
            (
                "gantt/date-format-mismatch",
                "dateFormat DD-MM-YYYY\nA :a, 2024-01-15, 3d",
                "dateFormat DD-MM-YYYY\nA :a, 15-01-2024, 20-01-2024",
            ),
            (
                "gantt/missing-date-format",
                "A :a, 2024-01-15, 3d",
                "dateFormat YYYY-MM-DD\nA :a, 2024-01-15, 3d",
            ),
            (
                "gantt/minute-duration",
                "dateFormat YYYY-MM-DD\nA :a, 2024-01-15, 30m",
                "dateFormat YYYY-MM-DD HH:mm\nA :a, 2024-01-15 09:00, 30m",
            ),
            (
                "gantt/unknown-calendar-entry",
                "excludes weekend\nA :a, 2024-01-15, 3d",
                "dateFormat DD-MM-YYYY\nexcludes weekends, Sunday, 2024-12-25, 26-12-2024\nincludes 2024-12-24\nA :a, 15-01-2024, 3d",
            ),
            (
                "gantt/weekend-without-excludes",
                "weekend friday\nA :a, 2024-01-15, 3d",
                "weekend friday\nexcludes weekends\nA :a, 2024-01-15, 3d",
            ),
            (
                "gantt/click-unknown-task",
                "click a href \"https://example.com\"\nA :a, 2024-01-15, 3d",
                "A :a, 2024-01-15, 3d\nclick a href \"https://example.com\"",
            ),
        ];
        for (code, bad, good) in cases {
            for (body, expected) in [(bad, true), (good, false)] {
                let source = format!("gantt\n{body}\n");
                let document = crate::parse(&source);
                let config = crate::LintConfig {
                    select: vec![code.to_owned()],
                    ..Default::default()
                };
                assert_eq!(
                    crate::lint(&document, &config)
                        .iter()
                        .any(|d| d.code == code),
                    expected,
                    "{code}: {body}"
                );
            }
        }
    }
}
