package theme

import (
	"fmt"
	"strconv"

	"github.com/gosuda/elegant-mermaid/internal/gen"
)

type Token uint8

const (
	Background Token = iota
	Foreground
	Line
	Accent
	Muted
	Surface
	Border
	Series0
	Series1
	Series2
	Series3
	Series4
	Series5
	Series6
	Series7
	Series8
	Series9
	Series10
	Series11
	Error
	Warning
	Success
	tokenCount
)

func (t Token) String() string {
	names := [...]string{"bg", "fg", "line", "accent", "muted", "surface", "border", "series0", "series1", "series2", "series3", "series4", "series5", "series6", "series7", "series8", "series9", "series10", "series11", "error", "warning", "success"}
	if t >= tokenCount {
		return ""
	}
	return names[t]
}

type UnknownThemeError struct{ Name string }

func (e *UnknownThemeError) Error() string { return fmt.Sprintf("unknown theme: %s", e.Name) }

type TextChoice uint8

const (
	TextForeground TextChoice = iota
	TextBackground
	TextPlate
)

type Theme struct {
	name    string
	colours [tokenCount]Colour
	strokes [tokenCount]Token
	text    [12]TextChoice
}

func Resolve(name string) (Theme, error) {
	if name == "" {
		name = "elegant-light"
	}
	for _, row := range gen.Themes {
		if row.Name == name {
			return resolveRow(row)
		}
	}
	return Theme{}, &UnknownThemeError{Name: name}
}

// ResolveConfigured applies explicit > document config > format default precedence,
// including themeVariables derivation when no explicit theme overrides the document.
func ResolveConfigured(explicitTheme, docTheme string, vars [][2]string, defaultTheme string) (Theme, error) {
	if explicitTheme != "" {
		return Resolve(explicitTheme)
	}
	chosen := defaultTheme
	if chosen == "" {
		chosen = "elegant-light"
	}
	if len(vars) > 0 {
		chosen = "base"
	}
	if docTheme != "" {
		chosen = docTheme
	}
	th, err := Resolve(chosen)
	if err != nil {
		return Theme{}, err
	}
	if len(vars) > 0 {
		th.applyVariables(vars)
	}
	return th, nil
}

func Names() []string {
	names := make([]string, len(gen.Themes))
	for i, row := range gen.Themes {
		names[i] = row.Name
	}
	return names
}

func resolveRow(row gen.Theme) (Theme, error) {
	t := Theme{name: row.Name}
	for token := range tokenCount {
		t.strokes[token] = token
		for _, value := range row.Tokens {
			if value.Token != token.String() {
				continue
			}
			c, err := ParseHex(value.Value)
			if err != nil {
				return Theme{}, err
			}
			t.colours[token] = c
		}
	}
	t.loadChoices()
	return t, nil
}

func (t *Theme) loadChoices() {
	for _, row := range gen.StrokeOk {
		if row.Theme != t.name || row.OK != 0 {
			continue
		}
		for token := range tokenCount {
			if token.String() == row.Token {
				t.strokes[token] = Line
			}
		}
	}
	for _, row := range gen.SeriesText {
		if row.Theme == t.name {
			t.text[row.Series] = TextChoice(row.Choice)
		}
	}
}

type themeVariableMap map[string]string

func newThemeVariableMap(vars [][2]string) themeVariableMap {
	lookup := make(themeVariableMap, len(vars))
	for _, pair := range vars {
		lookup[pair[0]] = pair[1]
	}
	return lookup
}

func (vars themeVariableMap) colour(key string) (Colour, bool) {
	raw, ok := vars[key]
	if !ok {
		return Colour{}, false
	}
	c, err := ParseHex(raw)
	if err != nil {
		return Colour{}, false
	}
	return c, true
}

func (vars themeVariableMap) darkMode(fallback bool) (dark, present bool) {
	switch vars["darkMode"] {
	case "true":
		return true, true
	case "false":
		return false, true
	default:
		return fallback, false
	}
}

func variableBorder(dark bool, c Colour) Colour {
	if dark {
		return MkBorderDark(c)
	}
	return MkBorderLight(c)
}

func (t *Theme) applyVariables(vars [][2]string) {
	lookup := newThemeVariableMap(vars)
	t.applySchemeVariables(lookup)
	t.applyTokenVariables(lookup)
	t.applySeriesVariables(lookup)
	t.correctPrimaryTextContrast(lookup)
	t.recomputeChoices()
}

func (t *Theme) applySchemeVariables(vars themeVariableMap) {
	bg, hasBg := vars.colour("background")
	if hasBg {
		t.colours[Background] = bg
	}
	dark, hasDark := vars.darkMode(IsDark(t.colours[Background]))
	if primary, ok := vars.colour("primaryColor"); ok {
		t.colours[Surface] = primary
		t.colours[Border] = variableBorder(dark, primary)
		t.colours[Foreground] = Invert(primary)
	}
	if secondary, ok := vars.colour("secondaryColor"); ok {
		t.colours[Accent] = variableBorder(dark, secondary)
	}
	if tertiary, ok := vars.colour("tertiaryColor"); ok {
		t.colours[Success] = tertiary
	}
	if (hasBg || hasDark) && t.name == "base" {
		t.colours[Line] = Invert(t.colours[Background])
	}
}

func (t *Theme) applyTokenVariables(vars themeVariableMap) {
	for _, pair := range []struct {
		key   string
		token Token
	}{
		{"mainBkg", Surface},
		{"nodeBkg", Surface},
		{"primaryTextColor", Foreground},
		{"nodeTextColor", Foreground},
		{"secondaryTextColor", Muted},
		{"primaryBorderColor", Border},
		{"nodeBorder", Border},
		{"arrowheadColor", Line},
		{"lineColor", Line},
		{"secondaryBorderColor", Accent},
		{"errorBkgColor", Error},
		{"noteBkgColor", Warning},
	} {
		if c, ok := vars.colour(pair.key); ok {
			t.colours[pair.token] = c
		}
	}
}

func (t *Theme) correctPrimaryTextContrast(vars themeVariableMap) {
	if _, ok := vars.colour("primaryColor"); !ok {
		return
	}
	_, primaryText := vars.colour("primaryTextColor")
	_, nodeText := vars.colour("nodeTextColor")
	if primaryText || nodeText {
		return
	}
	fill := t.colours[Surface]
	if Contrast(t.colours[Foreground], fill, 45) {
		return
	}
	y := Luminance(fill) + 3277
	if y*y >= 3277*(65536+3277) {
		t.colours[Foreground] = Colour{}
	} else {
		t.colours[Foreground] = Colour{R: 255, G: 255, B: 255}
	}
}

func (t *Theme) applySeriesVariables(vars themeVariableMap) {
	for i := range 12 {
		if c, ok := vars.colour("git" + strconv.Itoa(i)); ok {
			t.colours[Series0+Token(i)] = c
		}
	}
	for i := range 12 {
		if c, ok := vars.colour("cScale" + strconv.Itoa(i)); ok {
			t.colours[Series0+Token(i)] = c
		}
	}
	if c, ok := vars.colour("cScale12"); ok {
		if _, hasZeroIndexed := vars.colour("cScale11"); !hasZeroIndexed {
			t.colours[Series11] = c
		}
	}
	for i := range 12 {
		if c, ok := vars.colour("pie" + strconv.Itoa(i+1)); ok {
			t.colours[Series0+Token(i)] = c
		}
	}
}

func (t *Theme) recomputeChoices() {
	bg := t.colours[Background]
	surface := t.colours[Surface]
	fg := t.colours[Foreground]
	for token := range tokenCount {
		t.strokes[token] = token
	}
	for _, token := range []Token{
		Error, Warning, Success,
		Series0, Series1, Series2, Series3, Series4, Series5,
		Series6, Series7, Series8, Series9, Series10, Series11,
	} {
		c := t.colours[token]
		if !Contrast(c, bg, 30) || !Contrast(c, surface, 30) {
			t.strokes[token] = Line
		}
	}
	for i := range 12 {
		t.text[i] = seriesTextChoice(fg, bg, t.colours[Series0+Token(i)])
	}
}

func seriesTextChoice(fg, bg, fill Colour) TextChoice {
	yFg := int64(Luminance(fg)) + 3277
	yBg := int64(Luminance(bg)) + 3277
	yFill := int64(Luminance(fill)) + 3277
	fgOK := Contrast(fg, fill, 45)
	bgOK := Contrast(bg, fill, 45)
	numFg, denFg := max(yFg, yFill), min(yFg, yFill)
	numBg, denBg := max(yBg, yFill), min(yBg, yFill)
	switch {
	case fgOK && (!bgOK || numFg*denBg > numBg*denFg):
		return TextForeground
	case bgOK && (!fgOK || numBg*denFg > numFg*denBg):
		return TextBackground
	default:
		return TextPlate
	}
}

func (t Theme) Name() string { return t.name }
func (t Theme) Colour(token Token) Colour {
	if token >= tokenCount {
		return Colour{}
	}
	return t.colours[token]
}

func (t Theme) Stroke(token Token) Token {
	if token >= tokenCount {
		return Line
	}
	return t.strokes[token]
}

func (t *Theme) FillToken(row gen.Style, series uint8) string {
	if row.Name == "series-flow" {
		return t.Stroke(Series0 + Token(series%12)).String()
	}
	return row.Fill
}

func (t Theme) SeriesText(index uint8) TextChoice { return t.text[index%12] }
