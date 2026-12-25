package svg

import (
	"encoding/xml"
	"strings"
	"testing"

	mermaid "github.com/gosuda/elegant-mermaid"
	"github.com/gosuda/elegant-mermaid/internal/theme"
)

func TestSankeyClippedCenterlineContrastAndPrefix(t *testing.T) {
	source := []byte("sankey\nLeads,Qualified,100\nLeads,Thin,1\nQualified,Paid,60\nThin,Paid,1\n")
	doc := mermaid.Parse(source)

	for _, themeName := range []string{"elegant-light", "elegant-dark"} {
		svgBytes, err := mermaid.RenderSVG(t.Context(), doc, mermaid.SVGOptions{
			Theme:    themeName,
			IDPrefix: "sankey_",
		})
		if err != nil {
			t.Fatal(err)
		}
		out := string(svgBytes)
		if !strings.Contains(out, "<clipPath id='sankey_fc") || !strings.Contains(out, "clip-path='url(#sankey_fc") {
			t.Fatalf("%s: expected prefixed clipPath and clipped centerline:\n%s", themeName, out)
		}

		var parsed struct {
			Style string `xml:"style"`
		}
		if err := xml.Unmarshal(svgBytes, &parsed); err != nil {
			t.Fatalf("%s: invalid XML: %v", themeName, err)
		}
		rules := parseSVGStyleRules(parsed.Style)
		palette, err := theme.Resolve(themeName)
		if err != nil {
			t.Fatal(err)
		}
		bg := palette.Colour(theme.Background)
		foundCenterRule := false
		for selector, props := range rules {
			if strings.HasPrefix(selector, "emd-s-series-line-") {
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
		}
		if !foundCenterRule {
			t.Fatalf("%s: expected series-line rule for clipped Sankey centerline", themeName)
		}
	}
}
