use crate::{diag::Diagnostic, r#gen::lintrules::LintRule, model::journey::Model, source::Span};

use super::common::{Block, row_diagnostic};
use super::scan::{code_lines, error_start_in, replace_edit, safe_fix};

pub(crate) fn run(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    match row.code {
        "journey/empty-section" => {
            let mut task = 0;
            for section in &model.sections {
                while task < model.tasks.len()
                    && model.tasks[task].section_span.start < section.span.start
                {
                    task += 1;
                }
                if task == model.tasks.len() || model.tasks[task].section_span != section.span {
                    out.push(super::common::row_diagnostic(
                        row,
                        row.summary.into(),
                        section.span,
                        Vec::new(),
                    ));
                }
            }
        }
        "journey/task-without-actor" => {
            for task in &model.tasks {
                if task.without_actor {
                    out.push(super::common::row_diagnostic(
                        row,
                        row.summary.into(),
                        task.name_span,
                        Vec::new(),
                    ));
                }
            }
        }
        "journey/no-tasks" if model.tasks.is_empty() => {
            out.push(super::common::row_diagnostic(
                row,
                row.summary.into(),
                model.header_span,
                Vec::new(),
            ));
        }
        _ => {}
    }
    out
}

struct BareTask {
    start: usize,
    end: usize,
    edit_start: usize,
    edit_end: usize,
    data: String,
}

pub(crate) fn task_colons_missing(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for (line_start, line_end) in code_lines(b) {
        let Some(task) = bare_task(b.source.as_bytes(), line_start, line_end) else {
            continue;
        };
        if error_start_in(b, task.edit_start, line_end + 1).is_none() {
            continue;
        }
        let span = Span {
            start: task.start,
            end: task.end,
        };
        let mut diagnostic = row_diagnostic(row, row.summary.to_owned(), span, Vec::new());
        diagnostic.fixes = vec![safe_fix(
            "Insert the missing colons",
            vec![replace_edit(task.edit_start, task.edit_end, &task.data)],
        )];
        out.push(diagnostic);
    }
    out
}

fn is_blank(c: u8) -> bool {
    c == b' ' || c == b'\t'
}

fn skip_blanks(src: &[u8], mut from: usize, limit: usize) -> usize {
    while from < limit && src.get(from).is_some_and(|&c| is_blank(c)) {
        from += 1;
    }
    from
}

fn trim_end(src: &[u8], from: usize, mut end: usize) -> usize {
    while end > from && src.get(end - 1).is_some_and(|&c| is_blank(c)) {
        end -= 1;
    }
    end
}

fn bare_task(src: &[u8], line_start: usize, line_end: usize) -> Option<BareTask> {
    let start = skip_blanks(src, line_start, line_end);
    let end = trim_end(src, start, line_end);
    let (score_start, score_end) = score(src, start, end)?;
    if src.get(start..end)?.iter().any(|&c| c == b'#' || c == b';') {
        return None;
    }
    let mut name_end = trim_end(src, start, score_start);
    let colon_before = name_end > start && src.get(name_end - 1) == Some(&b':');
    if colon_before {
        name_end = trim_end(src, start, name_end - 1);
    }
    let mut actors = skip_blanks(src, score_end, end);
    let colon_after = actors < end && src.get(actors) == Some(&b':');
    if colon_after {
        actors = skip_blanks(src, actors + 1, end);
    }
    let missing = !colon_before || (!colon_after && actors < end);
    let has_colon = |from: usize, to: usize| src.get(from..to).is_some_and(|t| t.contains(&b':'));
    if name_end == start || !missing || has_colon(start, name_end) || has_colon(actors, end) {
        return None;
    }
    let mut data = format!(
        ": {}",
        String::from_utf8_lossy(src.get(score_start..score_end)?)
    );
    if actors < end {
        data.push_str(": ");
    }
    Some(BareTask {
        start,
        end,
        edit_start: name_end,
        edit_end: actors,
        data,
    })
}

/// The only word of the task line, split at blanks and colons, that is
/// all ASCII digits.
fn score(src: &[u8], start: usize, end: usize) -> Option<(usize, usize)> {
    let separator = |c: u8| is_blank(c) || c == b':';
    let mut found = Vec::new();
    let mut at = start;
    while at < end {
        if src.get(at).is_some_and(|&c| separator(c)) {
            at += 1;
            continue;
        }
        let word = at;
        while at < end && src.get(at).is_some_and(|&c| !separator(c)) {
            at += 1;
        }
        if src
            .get(word..at)
            .is_some_and(|w| w.iter().all(u8::is_ascii_digit))
        {
            found.push((word, at));
        }
    }
    match found.as_slice() {
        [only] => Some(*only),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn source_predicates() {
        let cases = [
            (
                "journey/empty-section",
                "journey\nsection A\nsection A\nTask:3:Bob\n",
                "journey\nsection A\nTask:3:Bob\nsection A\nTask:3:Bob\n",
            ),
            (
                "journey/task-without-actor",
                "journey\nTask:3\n",
                "journey\nTask:3:Bob\n",
            ),
            ("journey/no-tasks", "journey\n", "journey\nTask:3:Bob\n"),
            (
                "journey/task-without-actor",
                "journey\nTask:3: , ,\n",
                "journey\nTask:3: \u{a0}\n",
            ),
        ];
        for (code, trigger, clean) in cases {
            for row in crate::r#gen::lintrules::LINT_RULES
                .iter()
                .filter(|r| r.code == code)
            {
                for (text, want) in [(trigger, 1), (clean, 0)] {
                    let parsed = crate::syntax::journey::parse(text, &[]);
                    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
                    let (model, diagnostics) =
                        crate::model::journey::resolve(text, &parsed.document);
                    assert!(diagnostics.is_empty(), "{diagnostics:?}");
                    let got = super::run(&model, row);
                    assert_eq!(got.len(), want, "{code}: {got:?}");
                    assert!(
                        got.iter().all(|d| d.code == code
                            && d.message == row.summary
                            && d.help == row.help)
                    );
                }
            }
        }
    }

    #[test]
    fn task_colons_missing() {
        for (source, expected) in [
            (
                "journey\nsection A\nMake tea 5 Me\nWalk 3\nWork 1: Me, Cat\n",
                3,
            ),
            (
                "journey\nsection A\nMake tea: 5: Me\nStep 2 review 5 Me\nPlan 5 Me # later\nNo score here\n",
                0,
            ),
        ] {
            let config = crate::LintConfig {
                select: vec!["journey/task-colons-missing".to_owned()],
                ..Default::default()
            };
            let got = crate::lint(&crate::parse(source), &config);
            assert_eq!(got.len(), expected, "{source}: {got:?}");
            assert!(got.iter().all(|d| d.fixes.len() == 1), "{got:?}");
        }
    }
}
