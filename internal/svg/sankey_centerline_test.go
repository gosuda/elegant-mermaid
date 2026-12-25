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
		rules[strings.TrimPrefix(strings.TrimSpace(selector), ".")] = parseSankeySVGStyleProperties(body)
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
