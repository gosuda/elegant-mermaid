package svg_test

import (
	"encoding/xml"
	"strings"
	"testing"

	mermaid "github.com/gosuda/elegant-mermaid"
	"github.com/gosuda/elegant-mermaid/internal/theme"
)

func renderSankeyForTheme(t *testing.T, doc *mermaid.Document, themeName string) []byte {
	t.Helper()
	svgBytes, err := mermaid.RenderSVG(t.Context(), doc, mermaid.SVGOptions{
		LayoutOptions: mermaid.LayoutOptions{Theme: themeName},
		IDPrefix:      "sankey_",
	})
	if err != nil {
		t.Fatal(err)
	}
	out := string(svgBytes)
	if !strings.Contains(out, "<clipPath id='sankey_fc") || !strings.Contains(out, "clip-path='url(#sankey_fc") {
		t.Fatalf("%s: expected prefixed clipPath and clipped centerline:\n%s", themeName, out)
	}
	return svgBytes
}

func sankeyStyleRules(t *testing.T, svgBytes []byte, themeName string) map[string]map[string]string {
	t.Helper()
	var parsed struct {
		Style string `xml:"style"`
	}
	if err := xml.Unmarshal(svgBytes, &parsed); err != nil {
		t.Fatalf("%s: invalid XML: %v", themeName, err)
	}
	return parseSankeySVGStyleRules(parsed.Style)
}

func assertSankeyCenterlineContrast(t *testing.T, rules map[string]map[string]string, palette theme.Theme, bg theme.Colour, themeName string) {
	t.Helper()
	foundCenterRule := false
	for selector, props := range rules {
		if !strings.HasPrefix(selector, "emd-s-series-line-") {
			continue
		}
		foundCenterRule = true
		strokeHex := props["stroke"]
		strokeCol, err := theme.ParseHex(strokeHex)
		if err != nil {
			t.Fatalf("%s: invalid stroke hex %q: %v", themeName, strokeHex, err)
		}
		if !theme.Contrast(strokeCol, bg, 30) {
			t.Fatalf("%s: centerline stroke %s failed 3:1 contrast against %s", themeName, strokeHex, bg.Hex())
		}
	}
	if !foundCenterRule {
		t.Fatalf("%s: expected series-line rule for clipped Sankey centerline", themeName)
	}
}

func assertSankeyCenterlineTheme(t *testing.T, doc *mermaid.Document, themeName string) {
	t.Helper()
	svgBytes := renderSankeyForTheme(t, doc, themeName)
	palette, err := theme.Resolve(themeName)
	if err != nil {
		t.Fatal(err)
	}
	assertSankeyCenterlineContrast(t, sankeyStyleRules(t, svgBytes, themeName), palette, palette.Colour(theme.Background), themeName)
}

func TestSankeyClippedCenterlineContrastAndPrefix(t *testing.T) {
	source := []byte("sankey\nLeads,Qualified,100\nLeads,Thin,1\nQualified,Paid,60\nThin,Paid,1\n")
	doc := mermaid.Parse(source)
	for _, themeName := range []string{"elegant-light", "elegant-dark"} {
		assertSankeyCenterlineTheme(t, doc, themeName)
	}
}

func parseSankeySVGStyleRules(stylesheet string) map[string]map[string]string {
	rules := make(map[string]map[string]string)
	for rule := range strings.SplitSeq(stylesheet, "}") {
		selector, body, ok := strings.Cut(rule, "{")
		if !ok {
			continue
		}
		selector = strings.TrimSpace(selector)
		if i := strings.LastIndexByte(selector, ' '); i >= 0 {
			selector = selector[i+1:]
		}
		rules[strings.TrimPrefix(selector, ".")] = parseSankeySVGStyleProperties(body)
	}
	return rules
}

func parseSankeySVGStyleProperties(body string) map[string]string {
	properties := make(map[string]string)
	for declaration := range strings.SplitSeq(body, ";") {
		name, value, ok := strings.Cut(declaration, ":")
		if ok {
			properties[strings.TrimSpace(name)] = strings.TrimSpace(value)
		}
	}
	return properties
}

func sankeyPathStroke(start xml.StartElement, rules map[string]map[string]string) (string, bool) {
	className := ""
	style := ""
	clipped := false
	for _, attr := range start.Attr {
		switch attr.Name.Local {
		case "class":
			className = strings.TrimPrefix(attr.Value, "emd-s-")
		case "style":
			style = attr.Value
		case "clip-path":
			clipped = strings.Contains(attr.Value, "fc")
		}
	}
	if !clipped {
		return "", false
	}
	if value, ok := strings.CutPrefix(style, "stroke:"); ok {
		return strings.Split(value, ";")[0], true
	}
	return rules[className]["stroke"], true
}

func sankeyCenterlineStroke(t *testing.T, svgBytes []byte, rules map[string]map[string]string) string {
	t.Helper()
	decoder := xml.NewDecoder(strings.NewReader(string(svgBytes)))
	for {
		token, err := decoder.Token()
		if err != nil {
			break
		}
		start, ok := token.(xml.StartElement)
		if ok && start.Name.Local == "path" {
			if stroke, ok := sankeyPathStroke(start, rules); ok {
				return stroke
			}
		}
	}
	t.Fatalf("expected a clipped centerline stroke:\n%s", string(svgBytes))
	return ""
}

func TestSankeyFallbackCenterlineContrastOnCustomCanvas(t *testing.T) {
	source := []byte("sankey\nA,B,100\nA,C,1\nB,D,60\nC,D,1\n")
	doc := mermaid.Parse(source)
	svgBytes, err := mermaid.RenderSVG(t.Context(), doc, mermaid.SVGOptions{
		LayoutOptions: mermaid.LayoutOptions{Theme: "elegant-light"},
		Background:    "#60646c",
	})
	if err != nil {
		t.Fatal(err)
	}
	var parsed struct {
		Style string `xml:"style"`
	}
	if err := xml.Unmarshal(svgBytes, &parsed); err != nil {
		t.Fatal(err)
	}
	strokeHex := sankeyCenterlineStroke(t, svgBytes, parseSankeySVGStyleRules(parsed.Style))
	stroke, err := theme.ParseHex(strokeHex)
	if err != nil {
		t.Fatalf("invalid centerline stroke %q: %v", strokeHex, err)
	}
	canvas, err := theme.ParseHex("#60646c")
	if err != nil {
		t.Fatal(err)
	}
	if !theme.Contrast(stroke, canvas, 30) {
		t.Fatalf("centerline stroke %s failed 3:1 against custom canvas %s", strokeHex, canvas.Hex())
	}
}
