use crate::diag::{Diagnostic, Severity};
use crate::r#gen::lintrules::LintRule;
use crate::source::Span;

/// The internal view of one block that a common rule reads.
pub struct Block<'a> {
    pub source: &'a str,
    #[expect(
        dead_code,
        reason = "the CLI maps block spans to hosts; the core view stays block-relative"
    )]
    pub host_offset: usize,
    pub header: Span,
    pub kind: Option<&'static str>,
    pub frontmatter: Option<Span>,
    /// The frontmatter, directive, and comment-line spans the preprocessor
    /// removes.
    pub removed: &'a [Span],
    /// The syntax diagnostics of the block, in output order.
    pub syntax: &'a [Diagnostic],
}

type Rule = fn(&Block<'_>, &LintRule) -> Vec<Diagnostic>;

/// Runs the common rule of the row, or returns `None` when the row is not a
/// common rule. Rules that read a kind's syntax run only on a known kind.
pub(crate) fn run(b: &Block<'_>, row: &LintRule) -> Option<Vec<Diagnostic>> {
    use super::common_source as source;
    use super::common_text as text;
    let (rule, needs_kind): (Rule, bool) = match row.code {
        "common/acc-title-missing" => (acc_title_missing, false),
        "common/acc-descr-missing" => (acc_descr_missing, false),
        "common/no-experimental" => (no_experimental, false),
        "common/frontmatter-must-be-first" => (source::frontmatter_must_be_first, false),
        "common/byte-order-mark" => (source::byte_order_mark, false),
        "common/invisible-character" => (text::invisible_character, true),
        "common/nonstandard-space" => (text::nonstandard_space_rule, true),
        "common/lookalike-punctuation" => (text::lookalike_punctuation, true),
        "common/smart-quote-delimiters" => (text::smart_quote_delimiters, true),
        "common/unknown-entity" => (text::unknown_entity, true),
        "common/entity-missing-semicolon" => (text::entity_missing_semicolon, true),
        "common/html-entity" => (text::html_entity_rule, true),
        "common/backslash-escape" => (text::backslash_escape, true),
        "common/semicolon-in-text" => (text::semicolon_in_text, true),
        "common/reserved-word" => (text::reserved_word, true),
        "common/inline-comment" => (source::inline_comment, true),
        "common/foreign-comment" => (source::foreign_comment, true),
        "common/directive-as-comment" => (source::directive_as_comment, false),
        "common/directive-unterminated" => (source::directive_unterminated, false),
        "common/header-misspelled" => (source::header_misspelled, false),
        "common/frontmatter-unclosed" => (source::frontmatter_unclosed, false),
        "common/frontmatter-indented" => (source::frontmatter_indented, false),
        "common/mixed-indentation" => (source::mixed_indentation, true),
        "common/markdown-string-unquoted" => (text::markdown_string_unquoted, true),
        _ => return None,
    };
    Some(if needs_kind && b.kind.is_none() {
        Vec::new()
    } else {
        rule(b, row)
    })
}

pub(crate) fn acc_title_missing(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    missing_statement(b, row, "accTitle")
}

pub(crate) fn acc_descr_missing(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    missing_statement(b, row, "accDescr")
}

/// Warns when the header token ends in `-beta` (ASCII case folded) and names
/// the token itself: `block` is not beta, `block-beta` is.
pub(crate) fn no_experimental(b: &Block<'_>, row: &LintRule) -> Vec<Diagnostic> {
    let Some(token) = b.source.get(b.header.start..b.header.end) else {
        return Vec::new();
    };
    if !beta_token(token) {
        return Vec::new();
    }
    vec![row_diagnostic(
        row,
        row.summary.replace("KIND", token),
        b.header,
        Vec::new(),
    )]
}

fn beta_token(token: &str) -> bool {
    const SUFFIX: &str = "-beta";
    token.len() >= SUFFIX.len()
        && token.as_bytes()[token.len() - SUFFIX.len()..].eq_ignore_ascii_case(SUFFIX.as_bytes())
}

fn missing_statement(b: &Block<'_>, row: &LintRule, name: &str) -> Vec<Diagnostic> {
    if has_statement(b, name) {
        return Vec::new();
    }
    vec![row_diagnostic(
        row,
        row.summary.to_owned(),
        b.header,
        Vec::new(),
    )]
}

fn has_statement(b: &Block<'_>, name: &str) -> bool {
    for (start, end) in crate::lint::suppression::lines(b.source) {
        if b.frontmatter.is_some_and(|front| start < front.end) {
            continue;
        }
        let line = &b.source[start..end];
        let trimmed = line.trim_start_matches([' ', '\t']);
        if trimmed.starts_with("%%") {
            continue;
        }
        let Some(rest) = trimmed.strip_prefix(name) else {
            continue;
        };
        if rest.trim_start_matches([' ', '\t']).starts_with(':') {
            return true;
        }
    }
    false
}

/// Builds a rule diagnostic. The engine overwrites the severity with the
/// effective value, so the placeholder here never reaches the output.
pub(crate) fn row_diagnostic(
    row: &LintRule,
    message: String,
    span: Span,
    related: Vec<crate::diag::Related>,
) -> Diagnostic {
    Diagnostic {
        code: row.code,
        severity: Severity::Info,
        message,
        span,
        related,
        help: row.help.to_owned(),
        fixes: Vec::new(),
    }
}
