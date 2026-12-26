package cells

import (
	"strconv"
	"strings"
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/theme"
)

func TestQuantizedANSIPostMappingContrastAcrossAllThemes(t *testing.T) {
	for _, name := range theme.Names() {
		resolved, err := theme.Resolve(name)
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		lookup := func(tok Token) RGB { return RGB(resolved.Colour(theme.Token(tok))) }
		bg := lookup(TokenBG)
		for _, mode := range []ColorMode{ColorANSI16, ColorANSI256} {
			for tok := TokenLine; tok <= TokenSuccess; tok++ {
				seq := SGR(mode, tok, lookup)
				if seq == "\x1b[39m" {
					continue
				}
				target := int32(30)
				if tok == TokenMuted {
					target = 45
				}
				var mapped RGB
				if mode == ColorANSI256 {
					digits := strings.TrimSuffix(strings.TrimPrefix(seq, "\x1b[38;5;"), "m")
					idx, convErr := strconv.Atoi(digits)
					if convErr != nil {
						t.Fatalf("%s %v: malformed 256 SGR %q", name, tok, seq)
					}
					mapped = ansi256RGB(idx)
				} else {
					digits := strings.TrimSuffix(strings.TrimPrefix(seq, "\x1b["), "m")
					code, convErr := strconv.Atoi(digits)
					if convErr != nil {
						t.Fatalf("%s %v: malformed 16 SGR %q", name, tok, seq)
					}
					idx := code - 30
					if code >= 90 {
						idx = code - 90 + 8
					}
					mapped = ansi16RGB(idx)
				}
				if !theme.Contrast(mapped, bg, target) {
					t.Fatalf("%s mode=%d token=%v emitted %q (%v) failing contrast %d against bg %v", name, mode, tok, seq, mapped, target, bg)
				}
			}
		}
	}
}

func TestDefaultForegroundFallbackEmitsNoRedundantResets(t *testing.T) {
	c := canvas(t, 4, 1)
	c.PutLabel(0, 0, "A", 1, TokenMuted)
	c.PutLabel(1, 0, "B", 1, TokenFG)
	lookup := func(tok Token) RGB {
		switch tok {
		case TokenBG:
			return RGB{R: 250, G: 250, B: 250}
		case TokenFG:
			return RGB{R: 20, G: 20, B: 20}
		default:
			return RGB{R: 115, G: 115, B: 115}
		}
	}
	got := string(c.Serialise(CharsetUnicode, ColorANSI16, lookup))
	if got != "AB\n" {
		t.Fatalf("expected clean fallback without redundant SGR resets, got %q", got)
	}
}
