package lint

import (
	"strings"

	"github.com/gosuda/elegant-mermaid/internal/diag"
)

const (
	betaSuffix      = "-beta"
	titleWord       = "accTitle"
	descrWord       = "accDescr"
	kindPlaceholder = "KIND"
)

func commonRules() map[string]ruleFunc {
	return map[string]ruleFunc{
		"common/no-experimental":           common(noExperimental),
		"common/acc-title-missing":         common(accTitleMissing),
		"common/acc-descr-missing":         common(accDescrMissing),
		"common/frontmatter-must-be-first": anyBlock(frontmatterMustBeFirst),
		"common/byte-order-mark":           anyBlock(byteOrderMarkRule),
		"common/invisible-character":       common(invisibleCharacter),
		"common/nonstandard-space":         common(nonstandardSpace),
		"common/lookalike-punctuation":     common(lookalikePunctuation),
		"common/smart-quote-delimiters":    common(smartQuoteDelimiters),
		"common/unknown-entity":            common(unknownEntity),
		"common/entity-missing-semicolon":  common(entityMissingSemicolon),
		"common/html-entity":               common(htmlEntityRule),
		"common/backslash-escape":          common(backslashEscape),
		"common/semicolon-in-text":         common(semicolonInText),
		"common/reserved-word":             common(reservedWord),
		"common/inline-comment":            common(inlineComment),
		"common/foreign-comment":           common(foreignComment),
		"common/directive-as-comment":      anyBlock(directiveAsComment),
		"common/directive-unterminated":    anyBlock(directiveUnterminated),
		"common/header-misspelled":         anyBlock(headerMisspelled),
		"common/frontmatter-unclosed":      anyBlock(frontmatterUnclosed),
		"common/frontmatter-indented":      anyBlock(frontmatterIndented),
		"common/mixed-indentation":         common(mixedIndentation),
		"common/markdown-string-unquoted":  common(markdownStringUnquoted),
	}
}

func common(rule func(b *Block, row Row) []diag.Diagnostic) ruleFunc {
	return func(a *Analysis, row Row) []diag.Diagnostic {
		if !a.Block.Found {
			return nil
		}
		return rule(&a.Block, row)
	}
}

func anyBlock(rule func(b *Block, row Row) []diag.Diagnostic) ruleFunc {
	return func(a *Analysis, row Row) []diag.Diagnostic {
		return rule(&a.Block, row)
	}
}

func noExperimental(b *Block, row Row) []diag.Diagnostic {
	if !hasSuffixFold(b.Token, betaSuffix) {
		return nil
	}
	message := strings.Replace(row.Summary, kindPlaceholder, b.Token, 1)
	return []diag.Diagnostic{diagnostic(row, message, b.Header)}
}

func accTitleMissing(b *Block, row Row) []diag.Diagnostic {
	if declaresAccessibility(b, titleWord, ':') {
		return nil
	}
	return []diag.Diagnostic{diagnostic(row, row.Summary, b.Header)}
}

func accDescrMissing(b *Block, row Row) []diag.Diagnostic {
	if declaresAccessibility(b, descrWord, ':') || declaresAccessibility(b, descrWord, '{') {
		return nil
	}
	return []diag.Diagnostic{diagnostic(row, row.Summary, b.Header)}
}

func declaresAccessibility(b *Block, word string, delimiter byte) bool {
	for pos := b.Header.End; pos < len(b.Source); {
		ln := lineAt(b.Source, pos)
		pos = ln.next
		start := skipBlanks(b.Source, ln.start, ln.end)
		if containsOffset(b.Removed, start) || !hasPrefixAt(b.Source, start, ln.end, word) {
			continue
		}
		at := skipBlanks(b.Source, start+len(word), ln.end)
		if at < ln.end && b.Source[at] == delimiter {
			return true
		}
	}
	return false
}
