package lint

import (
	"strconv"
	"strings"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	"github.com/gosuda/elegant-mermaid/internal/model/quadrant"
	"github.com/gosuda/elegant-mermaid/internal/source"
)

func quadrantRule(m *quadrant.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	switch row.Code {
	case "quadrant/duplicate-point":
		out = quadrantDuplicatePoints(m, row)
	case "quadrant/duplicate-quadrant":
		out = quadrantDuplicateDeclarations(m, row)
	default:
		if quadrantHeaderMissing(m, row) {
			out = append(out, diagnostic(row, row.Summary, m.HeaderSpan))
		}
	}
	for i := range out {
		out[i].Help = row.Help
	}
	return out
}

func quadrantHeaderMissing(m *quadrant.Model, row Row) bool {
	switch row.Code {
	case "quadrant/no-points":
		return len(m.Points) == 0 && (m.HasXAxis || m.HasYAxis || len(m.QuadrantDeclarations) > 0)
	case "quadrant/missing-x-axis":
		return len(m.Points) > 0 && !m.HasXAxis
	case "quadrant/missing-y-axis":
		return len(m.Points) > 0 && !m.HasYAxis
	default:
		return false
	}
}

func quadrantDuplicatePoints(m *quadrant.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	names := map[string]bool{}
	for _, point := range m.Points {
		if names[point.LabelKey] {
			out = append(out, diagnostic(row, row.Summary, point.LabelSpan))
		}
		names[point.LabelKey] = true
	}
	return out
}

func quadrantDuplicateDeclarations(m *quadrant.Model, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	regions := map[int]bool{}
	for _, declaration := range m.QuadrantDeclarations {
		if regions[declaration.Number] {
			out = append(out, diagnostic(row, row.Summary, declaration.Span))
		}
		regions[declaration.Number] = true
	}
	return out
}

type quadrantCoordinate struct {
	start, end int
	text       string
	value      float64
}

func quadrantCoordinates(b *Block, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	for _, ln := range codeLines(b) {
		bracket, coords, ok := quadrantPointCoordinates(b.Source, ln)
		if !ok {
			continue
		}
		if _, broken := errorStartIn(b, bracket, ln.end+1); broken {
			out = append(out, quadrantPointDiagnostics(b, ln, coords, row)...)
		}
	}
	return out
}

func quadrantPointDiagnostics(b *Block, ln sourceLine, coords [2]quadrantCoordinate, row Row) []diag.Diagnostic {
	var out []diag.Diagnostic
	var edits []diag.Edit
	inRange := true
	for _, c := range coords {
		if c.value < 0 || c.value > 1 {
			inRange = false
			continue
		}
		if quadrantReadable(c.text) {
			continue
		}
		canonical := quadrantCanonical(c.text, c.value)
		out = append(out, diagnostic(row, "coordinate "+c.text+" must be written as "+canonical, source.Span{Start: c.start, End: c.end}))
		edits = append(edits, replaceEdit(c.start, c.end, canonical))
	}
	if len(edits) == 0 || !inRange {
		return out
	}
	if _, anchored := errorStartIn(b, edits[0].Span.Start, ln.end+1); anchored {
		out[0].Fixes = []diag.Fix{safeFix("Rewrite the coordinates as 0, 1, or 0.ddd", edits...)}
	}
	return out
}

func quadrantPointCoordinates(src []byte, ln sourceLine) (int, [2]quadrantCoordinate, bool) {
	var coords [2]quadrantCoordinate
	text := string(src[ln.start:ln.end])
	colon := strings.Index(text, ":")
	if colon < 0 {
		return 0, coords, false
	}
	at := skipBlanks(src, ln.start+colon+1, ln.end)
	if at >= ln.end || src[at] != '[' {
		return 0, coords, false
	}
	bracket := at
	for i, sep := range [...]byte{',', ']'} {
		c, next, ok := quadrantNumber(src, skipBlanks(src, at+1, ln.end), ln.end)
		next = skipBlanks(src, next, ln.end)
		if !ok || next >= ln.end || src[next] != sep {
			return 0, coords, false
		}
		coords[i], at = c, next
	}
	return bracket, coords, true
}

func quadrantDigits(src []byte, at, end int) int {
	next := at
	for next < end && isDecimalDigit(src[next]) {
		next++
	}
	return next
}

func quadrantSign(src []byte, at, end int) int {
	if at < end && (src[at] == '+' || src[at] == '-') {
		return at + 1
	}
	return at
}

func quadrantFraction(src []byte, at, end int) (int, int) {
	if at >= end || src[at] != '.' {
		return at, 0
	}
	next := quadrantDigits(src, at+1, end)
	return next, next - (at + 1)
}

func quadrantNumber(src []byte, at, end int) (quadrantCoordinate, int, bool) {
	start := at
	at = quadrantSign(src, at, end)
	wholeEnd := quadrantDigits(src, at, end)
	digits := wholeEnd - at
	at = wholeEnd
	fractionEnd, fractionDigits := quadrantFraction(src, at, end)
	at, digits = fractionEnd, digits+fractionDigits
	value, err := strconv.ParseFloat(string(src[start:at]), 64)
	if digits == 0 || err != nil {
		return quadrantCoordinate{}, at, false
	}
	return quadrantCoordinate{start: start, end: at, text: string(src[start:at]), value: value}, at, true
}

func quadrantReadable(text string) bool {
	if text == "0" || text == "1" {
		return true
	}
	return len(text) > 2 && strings.HasPrefix(text, "0.") && allASCIIDigits([]byte(text[2:]))
}

func quadrantCanonical(text string, value float64) string {
	if value >= 1 {
		return "1"
	}
	_, fraction, _ := strings.Cut(text, ".")
	if strings.Trim(fraction, "0") == "" {
		return "0"
	}
	return "0." + fraction
}

var quadrantRuleNames = []string{
	"duplicate-point", "no-points", "missing-x-axis", "missing-y-axis", "duplicate-quadrant",
	"coordinate-format",
}

func quadrantRuleDiagnostics(a *Analysis, row Row) []diag.Diagnostic {
	if row.Code == "quadrant/coordinate-format" {
		return quadrantCoordinates(&a.Block, row)
	}
	a.parseKind()
	return quadrantRule(a.quadrantModel, row)
}
