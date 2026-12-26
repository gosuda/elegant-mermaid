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
	sc := scopedPrefixScene(t)

	uStr := renderScopedSVG(t, sc, Options{Theme: "elegant-light", Title: "Pipeline", Description: "Control"})
	assertUnprefixedSVG(t, uStr)

	lightOut := renderScopedSVG(t, sc, Options{
		Theme:       "elegant-light",
		IDPrefix:    "doc:1.",
		Title:       "Light pipeline",
		Description: "First inline diagram",
		Look:        scene.Look{Kind: scene.LookHandDrawn, Seed: 7},
	})
	darkOut := renderScopedSVG(t, sc, Options{
		Theme:       "elegant-dark",
		IDPrefix:    "fig_2-",
		Title:       "Dark pipeline",
		Description: "Second inline diagram",
	})
	assertPrefixedSVGAttributes(t, lightOut, darkOut)

	lightTheme, err := theme.Resolve("elegant-light")
	if err != nil {
		t.Fatal(err)
	}
	darkTheme, err := theme.Resolve("elegant-dark")
	if err != nil {
		t.Fatal(err)
	}
	for _, order := range [][2]string{{lightOut, darkOut}, {darkOut, lightOut}} {
		rules := parseMergedScopedRules(t, order[0], order[1])
		assertScopedThemePair(t, rules, lightTheme, darkTheme)
	}
}

func scopedPrefixScene(t *testing.T) scene.Scene {
	t.Helper()
	source := []byte("flowchart LR\n  accTitle: Pipeline\n  accDescr: Light and dark inline check\n  A[Build] --> B[Deploy]\n")
	in, err := layout.ParseDiagram(source).Input(scene.ProfileVector, scene.Options{})
	if err != nil {
		t.Fatal(err)
	}
	sc, _, err := layout.Layout(in)
	if err != nil {
		t.Fatal(err)
	}
	return sc
}

func renderScopedSVG(t *testing.T, sc scene.Scene, opts Options) string {
	t.Helper()
	var out bytes.Buffer
	if err := Write(&out, sc, opts); err != nil {
		t.Fatal(err)
	}
	return out.String()
}

func assertUnprefixedSVG(t *testing.T, out string) {
	t.Helper()
	if strings.Contains(out, "<svg id=") || !strings.Contains(out, "\n.emd-bg{") {
		t.Fatalf("unprefixed standalone SVG must stay unscoped:\n%s", out)
	}
}

func assertPrefixedSVGAttributes(t *testing.T, lightOut, darkOut string) {
	t.Helper()
	if !strings.HasPrefix(lightOut, "<svg id='doc:1.svg' ") {
		t.Fatalf("expected root id='doc:1.svg', got:\n%s", lightOut[:min(120, len(lightOut))])
	}
	if !strings.HasPrefix(darkOut, "<svg id='fig_2-svg' ") {
		t.Fatalf("expected root id='fig_2-svg', got:\n%s", darkOut[:min(120, len(darkOut))])
	}
	if !strings.Contains(lightOut, "aria-labelledby='doc:1.title'") || !strings.Contains(lightOut, "aria-describedby='doc:1.desc'") {
		t.Fatalf("missing prefixed accessible attributes on light SVG")
	}
}

func parseMergedScopedRules(t *testing.T, first, second string) map[string]map[string]string {
	t.Helper()
	combined := "<div xmlns='http://www.w3.org/1999/xhtml'>" + first + second + "</div>"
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
	return mergedRules
}

func assertScopedThemePair(t *testing.T, rules map[string]map[string]string, lightTheme, darkTheme theme.Theme) {
	t.Helper()
	assertRuleFill(t, rules, `#doc\:1\.svg .emd-bg`, lightTheme.Colour(theme.Background).Hex(), "light bg")
	assertRuleFill(t, rules, `#fig_2-svg .emd-bg`, darkTheme.Colour(theme.Background).Hex(), "dark bg")
	assertRuleFill(t, rules, `#doc\:1\.svg .emd-s-text`, lightTheme.Colour(theme.Foreground).Hex(), "light text")
	assertRuleFill(t, rules, `#fig_2-svg .emd-s-text`, darkTheme.Colour(theme.Foreground).Hex(), "dark text")
	assertAnyRuleFill(t, rules, []string{`#doc\:1\.svg .emd-s-mark`, `#doc\:1\.svg .emd-f-mark`}, "light marker")
	assertRuleFill(t, rules, `#fig_2-svg .emd-s-mark`, darkTheme.Colour(darkTheme.Stroke(theme.Line)).Hex(), "dark marker")
}

func assertRuleFill(t *testing.T, rules map[string]map[string]string, selector, want, label string) {
	t.Helper()
	if got := rules[selector]["fill"]; got != want {
		t.Fatalf("%s fill = %q, want %q", label, got, want)
	}
}

func assertAnyRuleFill(t *testing.T, rules map[string]map[string]string, selectors []string, label string) {
	t.Helper()
	for _, selector := range selectors {
		if rules[selector]["fill"] != "" {
			return
		}
	}
	t.Fatalf("missing %s fill rule in %v", label, rules)
}
