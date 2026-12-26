package cells

import (
	"strconv"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/theme"
)

type Token = theme.Token

const (
	TokenBG Token = iota
	TokenFG
	TokenLine
	TokenAccent
	TokenMuted
	TokenSurface
	TokenBorder
	TokenSeries0
	TokenSeries1
	TokenSeries2
	TokenSeries3
	TokenSeries4
	TokenSeries5
	TokenSeries6
	TokenSeries7
	TokenSeries8
	TokenSeries9
	TokenSeries10
	TokenSeries11
	TokenError
	TokenWarning
	TokenSuccess
)

type ColorMode uint8

const (
	ColorNone ColorMode = iota
	ColorANSI16
	ColorANSI256
	ColorTruecolor
)

type (
	RGB          = theme.Colour
	ColourLookup func(Token) RGB
)

const (
	defaultForegroundSGR = "\x1b[39m"
	maxPaletteAdjustDist = 16384
	neutralChromaCeiling = 24
)

var (
	cubeLevels = [6]uint8{0, 95, 135, 175, 215, 255}
	xterm16Raw = [16][3]uint8{
		{0, 0, 0}, {205, 0, 0}, {0, 205, 0}, {205, 205, 0},
		{0, 0, 238}, {205, 0, 205}, {0, 205, 205}, {229, 229, 229},
		{127, 127, 127}, {255, 0, 0}, {0, 255, 0}, {255, 255, 0},
		{92, 92, 255}, {255, 0, 255}, {0, 255, 255}, {255, 255, 255},
	}
)

func distance(a, b RGB) int {
	r := int(a.R) - int(b.R)
	g := int(a.G) - int(b.G)
	z := int(a.B) - int(b.B)
	return r*r + g*g + z*z
}

func isNeutral(c RGB) bool {
	hi := max(c.R, max(c.G, c.B))
	lo := min(c.R, min(c.G, c.B))
	return int(hi)-int(lo) <= neutralChromaCeiling
}

func isAchromatic(c RGB) bool {
	return c.R == c.G && c.G == c.B
}

func cube(v uint8) int {
	if v < 48 {
		return 0
	}
	if v < 114 {
		return 1
	}
	return (int(v) - 35) / 40
}

func ansi256RGB(index int) RGB {
	if index >= 232 && index <= 255 {
		g := uint8(8 + 10*(index-232))
		return RGB{R: g, G: g, B: g}
	}
	if index >= 16 && index <= 231 {
		n := index - 16
		return RGB{R: cubeLevels[n/36], G: cubeLevels[(n/6)%6], B: cubeLevels[n%6]}
	}
	return ansi16RGB(index & 15)
}

func ansi16RGB(index int) RGB {
	raw := xterm16Raw[index&15]
	return RGB{R: raw[0], G: raw[1], B: raw[2]}
}

func ANSI256(c RGB) int {
	r, g, b := cube(c.R), cube(c.G), cube(c.B)
	index := 16 + 36*r + 6*g + b
	cc := RGB{R: cubeLevels[r], G: cubeLevels[g], B: cubeLevels[b]}
	if c == cc {
		return index
	}
	avg := (int64(c.R) + int64(c.G) + int64(c.B)) / 3
	gi := 23
	if avg <= 238 {
		gi = max(0, int(geom.FloorDiv(avg-3, 10)))
	}
	grey := uint8(8 + 10*gi)
	if distance(c, RGB{R: grey, G: grey, B: grey}) < distance(c, cc) {
		return 232 + gi
	}
	return index
}

func ANSI16(c RGB) int {
	best := 0
	for i := 1; i < len(xterm16Raw); i++ {
		if distance(c, ansi16RGB(i)) < distance(c, ansi16RGB(best)) {
			best = i
		}
	}
	return best
}

func targetContrast10(token Token) int32 {
	if token == TokenMuted {
		return 45
	}
	return 30
}

func contrastANSI256(c, fg, bg RGB, token Token) (int, bool) {
	idx := ANSI256(c)
	if !theme.Contrast(fg, bg, 30) {
		return idx, true
	}
	target := targetContrast10(token)
	if theme.Contrast(ansi256RGB(idx), bg, target) {
		return idx, true
	}
	neutral := isNeutral(c)
	best, bestDist := -1, maxPaletteAdjustDist+1
	for j := 16; j <= 255; j++ {
		cand := ansi256RGB(j)
		if neutral && !isAchromatic(cand) {
			continue
		}
		d := distance(c, cand)
		if d <= maxPaletteAdjustDist && d < bestDist && theme.Contrast(cand, bg, target) {
			best, bestDist = j, d
		}
	}
	return best, best >= 0
}

func contrastANSI16(c, fg, bg RGB, token Token) (int, bool) {
	idx := ANSI16(c)
	if !theme.Contrast(fg, bg, 30) {
		return idx, true
	}
	target := targetContrast10(token)
	if theme.Contrast(ansi16RGB(idx), bg, target) {
		return idx, true
	}
	neutral := isNeutral(c)
	best, bestDist := -1, maxPaletteAdjustDist+1
	for j := 0; j < 16; j++ {
		cand := ansi16RGB(j)
		if neutral && !isAchromatic(cand) {
			continue
		}
		d := distance(c, cand)
		if d <= maxPaletteAdjustDist && d < bestDist && theme.Contrast(cand, bg, target) {
			best, bestDist = j, d
		}
	}
	return best, best >= 0
}

func ansi16SGR(i int) string {
	if i < 8 {
		return "\x1b[" + strconv.Itoa(30+i) + "m"
	}
	return "\x1b[" + strconv.Itoa(90+i-8) + "m"
}

func SGR(mode ColorMode, token Token, lookup ColourLookup) string {
	if token <= TokenFG {
		return defaultForegroundSGR
	}
	c := lookup(token)
	switch mode {
	case ColorTruecolor:
		return "\x1b[38;2;" + strconv.Itoa(int(c.R)) + ";" + strconv.Itoa(int(c.G)) + ";" + strconv.Itoa(int(c.B)) + "m"
	case ColorANSI256:
		i, ok := contrastANSI256(c, lookup(TokenFG), lookup(TokenBG), token)
		if !ok {
			return defaultForegroundSGR
		}
		return "\x1b[38;5;" + strconv.Itoa(i) + "m"
	case ColorANSI16:
		i, ok := contrastANSI16(c, lookup(TokenFG), lookup(TokenBG), token)
		if !ok {
			return defaultForegroundSGR
		}
		return ansi16SGR(i)
	default:
		return ""
	}
}
