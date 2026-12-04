use crate::diag::Diagnostic;
use crate::r#gen::lintrules::LintRule;
use crate::model::requirement::{IdDeclaration, Model, NodeRef};
use crate::source::Span;
use std::collections::BTreeSet;

pub(crate) fn run(model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    match row.code {
        "requirement/duplicate-name" => {
            for declaration in &model.declarations {
                let name = match declaration.node {
                    NodeRef::Requirement(index) => &model.requirements[index].name,
                    NodeRef::Element(index) => &model.elements[index].name,
                };
                if !name.is_empty() && !seen.insert(name.as_str()) {
                    out.push(super::common::row_diagnostic(
                        row,
                        row.summary.to_owned(),
                        declaration.span,
                        Vec::new(),
                    ));
                }
            }
        }
        "requirement/duplicate-id" => {
            for declaration in &model.id_declarations {
                let value = match declaration {
                    IdDeclaration::Field { requirement, field } => {
                        &model.requirements[*requirement].fields[*field].value
                    }
                    IdDeclaration::Discarded(value) => value,
                };
                if !seen.insert(value.value.as_str()) {
                    out.push(super::common::row_diagnostic(
                        row,
                        row.summary.to_owned(),
                        value.span,
                        Vec::new(),
                    ));
                }
            }
        }
        "requirement/undefined-reference" => {
            for relation in &model.relationships {
                let mut endpoints = [
                    (&relation.from, relation.from_node),
                    (&relation.to, relation.to_node),
                ];
                if endpoints[0].0.span.start > endpoints[1].0.span.start {
                    endpoints.swap(0, 1);
                }
                for (value, node) in endpoints {
                    if node.is_none() {
                        out.push(super::common::row_diagnostic(
                            row,
                            row.summary.to_owned(),
                            value.span,
                            Vec::new(),
                        ));
                    }
                }
            }
        }
        _ => {}
    }
    out
}

/// Reports each class name that a `:::` suffix or a `class` statement
/// applies and no classDef defines; the first class of every node is the
/// implicit `default`, which the rule leaves out.
pub(crate) fn undefined_class(source: &str, model: &Model, row: &LintRule) -> Vec<Diagnostic> {
    let defined: BTreeSet<&str> = model
        .class_definitions
        .iter()
        .map(|definition| definition.name.value.as_str())
        .collect();
    let mut seen = BTreeSet::new();
    let mut out: Vec<Diagnostic> = model
        .requirements
        .iter()
        .map(|requirement| &requirement.classes)
        .chain(model.elements.iter().map(|element| &element.classes))
        .flat_map(|classes| classes.iter().skip(1))
        .filter(|class| {
            !defined.contains(class.value.as_str())
                && seen.insert((class.span.start, class.span.end))
        })
        .map(|class| {
            let span = name_span(source, class.span);
            super::common::row_diagnostic(row, row.summary.to_owned(), span, Vec::new())
        })
        .collect();
    out.sort_by_key(|diagnostic| diagnostic.span.start);
    out
}

/// The span of a name token without the blanks that the lexer keeps around
/// an unquoted string.
fn name_span(source: &str, span: Span) -> Span {
    let Some(text) = source.get(span.start..span.end) else {
        return span;
    };
    let start = span.start + text.len() - text.trim_start().len();
    Span {
        start,
        end: start + text.trim().len(),
    }
}

#[cfg(test)]
#[path = "requirement_tests.rs"]
mod tests;
