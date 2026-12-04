use crate::{diag::Diagnostic, r#gen::lintrules::LintRule, model::quadrant::Model, source::Span};
use std::collections::BTreeSet;

use super::common::{Block, row_diagnostic};
use super::scan::{code_lines, error_start_in, replace_edit, safe_fix};
use super::suppression::skip_blanks;

pub(crate) fn run(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    match row.code {
        "quadrant/duplicate-point" => {
            let mut names = BTreeSet::new();
            for point in &model.points {
                if !names.insert(point.label_key.as_str()) {
                    out.push(super::common::row_diagnostic(
                        row,
                        row.summary.to_owned(),
                        point.label_span,
                        Vec::new(),
                    ));
                }
            }
        }
        "quadrant/duplicate-quadrant" => {
            let mut regions = BTreeSet::new();
            for declaration in &model.quadrant_declarations {
                if !regions.insert(declaration.number) {
                    out.push(super::common::row_diagnostic(
                        row,
                        row.summary.to_owned(),
                        declaration.span,
                        Vec::new(),
                    ));
                }
            }
        }
        _ => {}
    }
    let points = !model.points.is_empty();
    if (row.code == "quadrant/no-points"
        && !points
        && (model.has_x_axis || model.has_y_axis || !model.quadrant_declarations.is_empty()))
        || (row.code == "quadrant/missing-x-axis" && points && !model.has_x_axis)
        || (row.code == "quadrant/missing-y-axis" && points && !model.has_y_axis)
    {
        out.push(super::common::row_diagnostic(
            row,
            row.summary.to_owned(),
            model.header_span,
            Vec::new(),
        ));
    }
    out
}

#[derive(Clone, Copy, Default)]
struct Coordinate {
    start: usize,
    end: usize,
    value: f64,
}

pub(crate) fn coordinate_format(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for (start, end) in code_lines(b) {
        let Some((bracket, coords)) = point_coordinates(b.source.as_bytes(), start, end) else {
            continue;
        };
        if error_start_in(b, bracket, end + 1).is_some() {
            out.extend(point_diagnostics(b, end, coords, row));
        }
    }
    out
}

fn point_diagnostics(
    b: &Block<'_>,
    line_end: usize,
    coords: [Coordinate; 2],
    row: &LintRule,
) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let mut edits = Vec::new();
    let mut in_range = true;
    for c in coords {
        if c.value < 0.0 || c.value > 1.0 {
            in_range = false;
            continue;
        }
        let text = b.source.get(c.start..c.end).unwrap_or_default();
        if readable(text) {
            continue;
        }
        let canonical = canonical(text, c.value);
        let span = Span {
            start: c.start,
            end: c.end,
        };
        let message = format!("coordinate {text} must be written as {canonical}");
        out.push(row_diagnostic(row, message, span, Vec::new()));
        edits.push(replace_edit(c.start, c.end, &canonical));
    }
    let first = edits.first().map(|edit| edit.span.start);
    if let (true, Some(start), Some(diagnostic)) = (in_range, first, out.first_mut())
        && error_start_in(b, start, line_end + 1).is_some()
    {
        diagnostic.fixes = vec![safe_fix("Rewrite the coordinates as 0, 1, or 0.ddd", edits)];
    }
    out
}

/// The `[` of a point line and its two numeric coordinates.
fn point_coordinates(src: &[u8], start: usize, end: usize) -> Option<(usize, [Coordinate; 2])> {
    let colon = start + src.get(start..end)?.iter().position(|&c| c == b':')?;
    let bracket = skip_blanks(src, colon + 1, end);
    if bracket >= end || src.get(bracket) != Some(&b'[') {
        return None;
    }
    let mut coords = [Coordinate::default(); 2];
    let mut at = bracket;
    for (slot, separator) in coords.iter_mut().zip(*b",]") {
        let (coordinate, next) = number(src, skip_blanks(src, at + 1, end), end)?;
        let next = skip_blanks(src, next, end);
        if next >= end || src.get(next) != Some(&separator) {
            return None;
        }
        *slot = coordinate;
        at = next;
    }
    Some((bracket, coords))
}

fn number(src: &[u8], from: usize, end: usize) -> Option<(Coordinate, usize)> {
    let mut at = from;
    if at < end && matches!(src.get(at), Some(b'+' | b'-')) {
        at += 1;
    }
    let mut digits = 0;
    let mut run = |at: &mut usize| {
        while *at < end && src.get(*at).is_some_and(u8::is_ascii_digit) {
            *at += 1;
            digits += 1;
        }
    };
    run(&mut at);
    if at < end && src.get(at) == Some(&b'.') {
        at += 1;
        run(&mut at);
    }
    if digits == 0 {
        return None;
    }
    let value = std::str::from_utf8(src.get(from..at)?)
        .ok()?
        .parse::<f64>()
        .ok()?;
    Some((
        Coordinate {
            start: from,
            end: at,
            value,
        },
        at,
    ))
}

/// Whether the quadrant lexer reads the coordinate: `0`, `1`, or `0.`
/// followed by digits.
fn readable(text: &str) -> bool {
    text == "0"
        || text == "1"
        || text
            .strip_prefix("0.")
            .is_some_and(|digits| !digits.is_empty() && digits.bytes().all(|c| c.is_ascii_digit()))
}

fn canonical(text: &str, value: f64) -> String {
    if value >= 1.0 {
        return "1".to_owned();
    }
    let fraction = text.split_once('.').map_or("", |(_, fraction)| fraction);
    if fraction.trim_matches('0').is_empty() {
        "0".to_owned()
    } else {
        format!("0.{fraction}")
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn quadrant_rules() -> Result<(), &'static str> {
        let cases = [
            (
                "quadrant/duplicate-point",
                "A: [0.2, 0.3]\nA: [0.4, 0.5]",
                "A: [0.2, 0.3]\nB: [0.4, 0.5]",
            ),
            (
                "quadrant/no-points",
                "quadrant-1 Good",
                "quadrant-1 Good\nA: [0.2, 0.3]",
            ),
            (
                "quadrant/missing-x-axis",
                "A: [0.2, 0.3]",
                "x-axis Low --> High\nA: [0.2, 0.3]",
            ),
            (
                "quadrant/missing-y-axis",
                "A: [0.2, 0.3]",
                "y-axis Low --> High\nA: [0.2, 0.3]",
            ),
            (
                "quadrant/duplicate-quadrant",
                "quadrant-1 Good\nquadrant-1 Better",
                "quadrant-1 Good\nquadrant-2 Better",
            ),
            ("quadrant/no-points", "x-axis Low", "title Only title"),
            ("quadrant/no-points", "y-axis Low", ""),
        ];
        for (code, bad, good) in cases {
            for (body, expected) in [(bad, true), (good, false)] {
                let source = format!("quadrantChart\n{body}\n");
                let removed = crate::syntax::preprocess::preprocess(&source).removed;
                let document = crate::syntax::quadrant::parse(&source, &removed);
                assert!(
                    document.diagnostics.is_empty(),
                    "{source}: {:?}",
                    document.diagnostics
                );
                let (model, diagnostics) =
                    crate::model::quadrant::resolve(&source, &document.document);
                assert!(diagnostics.is_empty(), "{source}: {diagnostics:?}");
                let row = crate::r#gen::lintrules::LINT_RULES
                    .iter()
                    .find(|row| row.code == code)
                    .ok_or("registered quadrant rule")?;
                assert_eq!(
                    super::run(&model, row).iter().any(|d| d.code == code),
                    expected,
                    "{code}: {body}"
                );
            }
        }
        Ok(())
    }

    #[test]
    fn duplicate_point_spans_follow_source_order() -> Result<(), &'static str> {
        let source = "quadrantChart\nA: [0.2, 0.3]\nA: [0.4, 0.5]\nA: [0.6, 0.7]\n";
        let removed = crate::syntax::preprocess::preprocess(source).removed;
        let parsed = crate::syntax::quadrant::parse(source, &removed);
        assert!(parsed.diagnostics.is_empty());
        let (model, diagnostics) = crate::model::quadrant::resolve(source, &parsed.document);
        assert!(diagnostics.is_empty());
        let row = crate::r#gen::lintrules::LINT_RULES
            .iter()
            .find(|row| row.code == "quadrant/duplicate-point")
            .ok_or("registered rule")?;
        let spans: Vec<_> = super::run(&model, row)
            .into_iter()
            .map(|d| d.span)
            .collect();
        assert_eq!(
            spans,
            vec![
                crate::source::Span { start: 28, end: 29 },
                crate::source::Span { start: 42, end: 43 }
            ]
        );
        Ok(())
    }

    #[test]
    fn coordinate_format() {
        for (source, found, fixed) in [
            ("quadrantChart\n  A: [1.0, 0.5]\n  B: [0.2, 00.5]\n", 2, 2),
            (
                "quadrantChart\n  A: [0.5, 1]\n  B: [1.5, .5]\n  C: [0x5, 0.2]\n",
                1,
                0,
            ),
        ] {
            let config = crate::LintConfig {
                select: vec!["quadrant/coordinate-format".to_owned()],
                ..Default::default()
            };
            let got = crate::lint(&crate::parse(source), &config);
            let fixes: usize = got.iter().map(|d| d.fixes.len()).sum();
            assert_eq!((got.len(), fixes), (found, fixed), "{source}: {got:?}");
        }
    }
}
