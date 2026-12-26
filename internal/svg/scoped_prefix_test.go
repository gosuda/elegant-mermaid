package svg

import (
	"bytes"
	"encoding/xml"
	"strings"
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/layout"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/gosuda/elegant-mermaid/internal/theme"
)

func TestPrefixedSVGsIsolateStylesAndEscapeCSSSelectors(t *testing.T) {
	source := []byte("flowchart LR\n  accTitle: Pipeline\n  accDescr: Light and dark inline check\n  A[Build] --> B[Deploy]\n")
	in, err := layout.ParseDiagram(source).Input(scene.ProfileVector, scene.Options{})
	if err != nil {
		t.Fatal(err)
	}
	sc, _, err := layout.Layout(in)
	if err != nil {
		t.Fatal(err)
	}

	// Unprefixed control keeps standalone root without id and unscoped selectors.
	var unprefixed bytes.Buffer
	if err := Write(&unprefixed, sc, Options{Theme: "elegant-light", Title: "Pipeline", Description: "Control"}); err != nil {
		t.Fatal(err)
	}
	uStr := unprefixed.String()
	if strings.Contains(uStr, "<svg id=") || !strings.Contains(uStr, "\n.emd-bg{") {
		t.Fatalf("unprefixed standalone SVG must stay unscoped:\n%s", uStr)
	}

	// Prefixed inline SVGs with opposite themes and CSS-escaped characters.
	var lightBuf, darkBuf bytes.Buffer
	if err := Write(&lightBuf, sc, Options{
		Theme:       "elegant-light",
		IDPrefix:    "doc:1.",
		Title:       "Light pipeline",
		Description: "First inline diagram",
		Look:        scene.Look{Kind: scene.LookHandDrawn, Seed: 7},
	}); err != nil {
		t.Fatal(err)
	}
	if err := Write(&darkBuf, sc, Options{
		Theme:       "elegant-dark",
		IDPrefix:    "fig_2-",
		Title:       "Dark pipeline",
		Description: "Second inline diagram",
	}); err != nil {
		t.Fatal(err)
	}

	lightOut, darkOut := lightBuf.String(), darkBuf.String()
	if !strings.HasPrefix(lightOut, "<svg id='doc:1.svg' ") {
		t.Fatalf("expected root id='doc:1.svg', got:\n%s", lightOut[:min(120, len(lightOut))])
	}
	if !strings.HasPrefix(darkOut, "<svg id='fig_2-svg' ") {
		t.Fatalf("expected root id='fig_2-svg', got:\n%s", darkOut[:min(120, len(darkOut))])
	}
	if !strings.Contains(lightOut, "aria-labelledby='doc:1.title'") || !strings.Contains(lightOut, "aria-describedby='doc:1.desc'") {
		t.Fatalf("missing prefixed accessible attributes on light SVG")
	}

	lightTheme, _ := theme.Resolve("elegant-light")
	darkTheme, _ := theme.Resolve("elegant-dark")

	for _, order := range [][2]string{{lightOut, darkOut}, {darkOut, lightOut}} {
		combined := "<div xmlns='http://www.w3.org/1999/xhtml'>" + order[0] + order[1] + "</div>"
		var doc struct {
			SVGs []struct {
				ID    string `xml:"id,attr"`
				Style string `xml:"style"`
			} `xml:"svg"`
		}
		if err := xml.Unmarshal([]byte(combined), &doc); err != nil {
			t.Fatalf("invalid combined inline XHTML: %v", err)
		}
		mergedRules := map[string]map[string]string{}
		for _, svgEl := range doc.SVGs {
			for sel, props := range parseSVGStyleRules(svgEl.Style) {
				if !strings.HasPrefix(sel, "#") {
					t.Fatalf("unscoped selector %q in prefixed SVG %s", sel, svgEl.ID)
				}
				mergedRules[sel] = props
			}
		}
		if got := mergedRules[`#doc\:1\.svg .emd-bg`]["fill"]; got != lightTheme.Colour(theme.Background).Hex() {
			t.Fatalf("light bg = %q, want %q", got, lightTheme.Colour(theme.Background).Hex())
		}
		if got := mergedRules[`#fig_2-svg .emd-bg`]["fill"]; got != darkTheme.Colour(theme.Background).Hex() {
			t.Fatalf("dark bg = %q, want %q", got, darkTheme.Colour(theme.Background).Hex())
		}
		if got := mergedRules[`#doc\:1\.svg .emd-s-text`]["fill"]; got != lightTheme.Colour(theme.Foreground).Hex() {
			t.Fatalf("light text = %q, want %q", got, lightTheme.Colour(theme.Foreground).Hex())
		}
		if got := mergedRules[`#fig_2-svg .emd-s-text`]["fill"]; got != darkTheme.Colour(theme.Foreground).Hex() {
			t.Fatalf("dark text = %q, want %q", got, darkTheme.Colour(theme.Foreground).Hex())
		}
		if got := mergedRules[`#doc\:1\.svg .emd-s-mark`]["fill"]; got == "" {
			if got = mergedRules[`#doc\:1\.svg .emd-f-mark`]["fill"]; got == "" {
				t.Fatalf("missing light marker fill rule in %v", mergedRules)
			}
		}
		if got := mergedRules[`#fig_2-svg .emd-s-mark`]["fill"]; got != darkTheme.Colour(darkTheme.Stroke(theme.Line)).Hex() {
			t.Fatalf("dark marker fill = %q", got)
		}
	}
}
