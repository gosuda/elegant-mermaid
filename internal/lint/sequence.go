package lint

import (
	"bytes"
	"slices"
	"strings"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	model "github.com/gosuda/elegant-mermaid/internal/model/sequence"
	"github.com/gosuda/elegant-mermaid/internal/source"
)

const codeSequenceUnterminated = "sequence/unterminated"

var sequenceArrows = []string{
	"->>", "<<->>", "-->>", "<<-->>", "->", "-->", "-x", "--x", "-)", "--)",
	`--|\`, "--|/", `--\\`, "--//", "/|--", `\|--`, "//--", `\\--`,
	`-|\`, "-|/", `-\\`, "-//", "/|-", `\|-`, "//-", `\\-`,
}

var sequenceOpeners = []string{"loop", "rect", "opt", "alt", "par", "par_over", "critical", "break", "box"}

var sequenceStatementWords = []string{
	"loop", "rect", "opt", "alt", "par", "par_over", "critical", "break", "box", "else", "and", "option", "end",
	"note", "title", "participant", "actor", "create", "destroy", "activate", "deactivate", "autonumber",
	"link", "links", "properties", "details", "acctitle", "accdescr",
}

type sequenceMessage struct {
	from   string
	target int
	colon  int
}

type sequenceOpened struct {
	line    int
	indent  int
	keyword int
}

func umlKeywordAt(src []byte, at, limit int, word string) bool {
	end := at + len(word)
	if end > limit {
		return false
	}
	for i := range len(word) {
		if foldASCII(src[at+i]) != word[i] {
			return false
		}
	}
	return end == limit || !isWordByte(src[end])
}

func umlKeywordIn(src []byte, at, limit int, words []string) (string, bool) {
	for _, word := range words {
		if umlKeywordAt(src, at, limit, word) {
			return word, true
		}
	}
	return "", false
}

func umlQuoted(src []byte, from, at int) bool {
	return bytes.Count(src[from:at], []byte{'"'})%2 == 1
}

func umlGluedByte(c byte) bool {
	return c == '"' || c >= 0x80 || isWordByte(c)
}

func umlGluedQuote(src []byte, start, end int) (source.Span, bool) {
	open := -1
	for i := start; i < end; i++ {
		switch {
		case src[i] != '"':
		case open < 0:
			open = i
		case i+1 < end && umlGluedByte(src[i+1]):
			last := i
			for j := i + 1; j < end && !isBlank(src[j]); j++ {
				if src[j] == '"' {
					last = j
				}
			}
			return source.Span{Start: open, End: last + 1}, true
		default:
			open = -1
		}
	}
	return source.Span{}, false
}

func umlLabelDoubleInDouble(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, ln := range codeLines(b) {
		span, ok := umlGluedQuote(b.Source, ln.start, ln.end)
		if !ok {
			continue
		}
		if _, anchored := errorStartIn(b, span.Start, ln.end+1); anchored {
			out = append(out, diagnostic(row, row.Summary, span))
		}
	}
	return out
}

func sequenceArrowAt(src []byte, at, limit int) int {
	for _, arrow := range sequenceArrows {
		if hasPrefixAt(src, at, limit, arrow) {
			return len(arrow)
		}
	}
	return 0
}

func sequenceMessageAt(src []byte, start, end int) (sequenceMessage, bool) {
	first := skipBlanks(src, start, end)
	if _, keyword := umlKeywordIn(src, first, end, sequenceStatementWords); keyword {
		return sequenceMessage{}, false
	}
	for at := first; at < end; at++ {
		arrow := sequenceArrowAt(src, at, end)
		if arrow == 0 {
			continue
		}
		from := string(src[first:trimEnd(src, first, at)])
		target := at + arrow
		if target < end && (src[target] == '+' || src[target] == '-') {
			target++
		}
		colon := bytes.IndexByte(src[target:end], ':')
		if colon >= 0 {
			colon += target
		}
		return sequenceMessage{from: from, target: target, colon: colon}, from != ""
	}
	return sequenceMessage{}, false
}

func sequenceAliasAt(text string) int {
	for i := 0; i+3 < len(text); i++ {
		if isBlank(text[i]) && foldASCII(text[i+1]) == 'a' && foldASCII(text[i+2]) == 's' && isBlank(text[i+3]) {
			return i
		}
	}
	return len(text)
}

func sequenceDeclared(src []byte, at, end int) (string, bool) {
	if umlKeywordAt(src, at, end, "create") {
		at = skipBlanks(src, at+len("create"), end)
	}
	keyword, ok := umlKeywordIn(src, at, end, []string{"participant", "actor"})
	if !ok {
		return "", false
	}
	rest := string(src[at+len(keyword) : end])
	rest = rest[:sequenceAliasAt(rest)]
	if metadata := strings.Index(rest, "@{"); metadata >= 0 {
		rest = rest[:metadata]
	}
	name := strings.Trim(rest, " \t")
	return name, name != ""
}

func sequenceKnownNames(src []byte, lines []sourceLine) map[string]bool {
	known := map[string]bool{}
	for _, ln := range lines {
		if name, ok := sequenceDeclared(src, skipBlanks(src, ln.start, ln.end), ln.end); ok {
			known[name] = true
			continue
		}
		m, ok := sequenceMessageAt(src, ln.start, ln.end)
		if !ok || m.colon < 0 {
			continue
		}
		known[m.from] = true
		target := skipBlanks(src, m.target, m.colon)
		known[string(src[target:trimEnd(src, target, m.colon)])] = true
	}
	return known
}

func sequenceColonAt(src []byte, start, end int, known map[string]bool) (int, bool) {
	blank := bytes.IndexAny(src[start:end], " \t")
	if blank < 0 {
		return end, true
	}
	return start + blank, known[string(src[start:start+blank])] && !known[string(src[start:end])]
}

func sequenceMessageColonMissing(b *Block, row Row) []diag.Diagnostic {
	lines := codeLines(b)
	var known map[string]bool
	var out []diag.Diagnostic
	for _, ln := range lines {
		m, ok := sequenceMessageAt(b.Source, ln.start, ln.end)
		if !ok || m.colon >= 0 || bytes.IndexByte(b.Source[ln.start:ln.end], ';') >= 0 {
			continue
		}
		start := skipBlanks(b.Source, m.target, ln.end)
		end := trimEnd(b.Source, start, ln.end)
		if _, anchored := errorStartIn(b, m.target, ln.end+1); start == end || !anchored {
			continue
		}
		if known == nil {
			known = sequenceKnownNames(b.Source, lines)
		}
		found := diagnostic(row, row.Summary, source.Span{Start: start, End: end})
		if at, ok := sequenceColonAt(b.Source, start, end, known); ok {
			found.Fixes = []diag.Fix{safeFix("Insert : after "+string(b.Source[start:at]), replaceEdit(at, at, ":"))}
		}
		out = append(out, found)
	}
	return out
}

func sequenceBlockUnclosed(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, d := range b.Syntax {
		if d.Severity != diag.SeverityError || d.Code != codeSequenceUnterminated {
			continue
		}
		opener, ok := umlKeywordIn(b.Source, d.Span.Start, len(b.Source), sequenceOpeners)
		if !ok {
			continue
		}
		found := diagnostic(row, row.Summary, source.Span{Start: d.Span.Start, End: d.Span.Start + len(opener)})
		if closers, ok := sequenceClosers(b, d.Span.Start); ok {
			found.Fixes = []diag.Fix{safeFix("Append end for each open block", replaceEdit(len(b.Source), len(b.Source), closers))}
		}
		out = append(out, found)
	}
	return out
}

func sequenceOpenBlocks(b *Block) []sequenceOpened {
	var open []sequenceOpened
	for _, ln := range codeLines(b) {
		indent := skipBlanks(b.Source, ln.start, ln.end)
		for at := ln.start; at <= ln.end; {
			end := ln.end
			if stop := bytes.IndexByte(b.Source[at:ln.end], ';'); stop >= 0 {
				end = at + stop
			}
			first := skipBlanks(b.Source, at, end)
			if _, ok := umlKeywordIn(b.Source, first, end, sequenceOpeners); ok {
				open = append(open, sequenceOpened{line: ln.start, indent: indent, keyword: first})
			} else if umlKeywordAt(b.Source, first, end, "end") && len(open) > 0 {
				open = open[:len(open)-1]
			}
			at = end + 1
		}
	}
	return open
}

func sequenceClosers(b *Block, innermost int) (string, bool) {
	open := sequenceOpenBlocks(b)
	if len(open) == 0 || open[len(open)-1].keyword != innermost {
		return "", false
	}
	newline := "\n"
	if bytes.HasSuffix(b.Source, []byte("\r\n")) {
		newline = "\r\n"
	}
	terminated := bytes.HasSuffix(b.Source, []byte("\n"))
	var text strings.Builder
	for i := len(open) - 1; i >= 0; i-- {
		if !terminated {
			text.WriteString(newline)
		}
		text.Write(b.Source[open[i].line:open[i].indent])
		text.WriteString("end")
		if terminated {
			text.WriteString(newline)
		}
	}
	return text.String(), true
}

func sequenceNotePositionOf(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, ln := range codeLines(b) {
		at := skipBlanks(b.Source, ln.start, ln.end)
		if !umlKeywordAt(b.Source, at, ln.end, "note") {
			continue
		}
		side := skipBlanks(b.Source, at+len("note"), ln.end)
		word, ok := umlKeywordIn(b.Source, side, ln.end, []string{"left", "right"})
		if !ok || side == at+len("note") {
			continue
		}
		next := skipBlanks(b.Source, side+len(word), ln.end)
		if next == side+len(word) || next == ln.end || umlKeywordAt(b.Source, next, ln.end, "of") {
			continue
		}
		if _, anchored := errorStartIn(b, side, ln.end+1); !anchored {
			continue
		}
		written := string(b.Source[side : side+len(word)])
		found := diagnostic(row, row.Summary, source.Span{Start: side, End: side + len(word)})
		found.Fixes = []diag.Fix{safeFix("Replace "+written+" with "+written+" of", replaceEdit(side, side+len(word), written+" of"))}
		out = append(out, found)
	}
	return out
}

func sequenceDuplicateParticipant(m *model.Model, row Row) []diag.Diagnostic {
	seen := make(map[string]bool)
	var out []diag.Diagnostic
	for _, d := range m.Declarations {
		if seen[d.ID] {
			out = append(out, diagnostic(row, row.Summary, d.Span))
		}
		seen[d.ID] = true
	}
	return out
}

func sequencePreferExplicitParticipants(m *model.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	seen := make([]bool, len(m.Actors))
	for _, event := range m.Events {
		message, ok := event.(*model.Message)
		if !ok {
			continue
		}
		for _, index := range []int{message.From, message.To} {
			if seen[index] {
				continue
			}
			seen[index] = true
			actor := m.Actors[index]
			declared := slices.ContainsFunc(m.Declarations, func(d model.ActorDeclaration) bool { return d.ID == actor.ID && d.Span.Start < message.Span.Start })
			if !declared {
				out = append(out, diagnostic(row, row.Summary, actor.Span))
			}
		}
	}
	return out
}

func sequenceNoActivateWithoutDeactivate(m *model.Model, row Row) []diag.Diagnostic {
	stacks := make([][]source.Span, len(m.Actors))
	var spans []source.Span
	for _, activation := range m.ActivationHistory {
		stack := stacks[activation.Actor]
		if activation.Open {
			stacks[activation.Actor] = append(stack, activation.Span)
			continue
		}
		if len(stack) == 0 {
			spans = append(spans, activation.Span)
			continue
		}
		stacks[activation.Actor] = stack[:len(stack)-1]
	}
	for _, stack := range stacks {
		spans = append(spans, stack...)
	}
	slices.SortFunc(spans, func(a, b source.Span) int { return a.Start - b.Start })
	var out []diag.Diagnostic
	for _, span := range spans {
		out = append(out, diagnostic(row, row.Summary, span))
	}
	return out
}

var sequenceRuleNames = []string{
	"duplicate-participant", "prefer-explicit-participants", "no-activate-without-deactivate",
	"message-colon-missing", "block-unclosed", "note-position-of",
}

func sequenceRuleDiagnostics(a *Analysis, row Row) []diag.Diagnostic {
	switch row.Code {
	case "sequence/message-colon-missing":
		return sequenceMessageColonMissing(&a.Block, row)
	case "sequence/block-unclosed":
		return sequenceBlockUnclosed(&a.Block, row)
	case "sequence/note-position-of":
		return sequenceNotePositionOf(&a.Block, row)
	}
	a.parseKind()
	switch row.Code {
	case "sequence/duplicate-participant":
		return sequenceDuplicateParticipant(a.sequenceModel, row)
	case "sequence/prefer-explicit-participants":
		return sequencePreferExplicitParticipants(a.sequenceModel, row)
	case "sequence/no-activate-without-deactivate":
		return sequenceNoActivateWithoutDeactivate(a.sequenceModel, row)
	}
	return nil
}
