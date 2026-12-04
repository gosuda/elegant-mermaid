//! The flowchart rules that read the block text instead of the resolved
//! model. `internal/lint/flowchart_text.go` is the Go twin.

use crate::diag::Diagnostic;
use crate::r#gen::lintrules::LintRule;
use crate::source::Span;

use super::common::{Block, row_diagnostic};

fn is_blank(c: u8) -> bool {
    c == b' ' || c == b'\t'
}

fn skip_blanks(src: &[u8], mut from: usize, limit: usize) -> usize {
    while from < limit && is_blank(src[from]) {
        from += 1;
    }
    from
}

fn plain(row: &LintRule, span: Span) -> Diagnostic {
    row_diagnostic(row, row.summary.to_owned(), span, Vec::new())
}

pub(crate) fn prefer_flowchart(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    if b.source.get(b.header.start..b.header.end) != Some("graph") {
        return Vec::new();
    }
    vec![plain(row, b.header)]
}

pub(crate) fn require_direction(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let src = b.source.as_bytes();
    let at = skip_blanks(src, b.header.end, src.len());
    if at < src.len() && !matches!(src[at], b'\r' | b'\n' | b';') {
        return Vec::new();
    }
    vec![plain(row, b.header)]
}
