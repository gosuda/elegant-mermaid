package tui

import (
	"image"
	"unicode/utf8"

	"github.com/gosuda/elegant-mermaid/internal/termgfx"
)

type State struct {
	Path, Kind, Theme                       string
	Width, Height, Block, Blocks            int
	Mode                                    termgfx.Mode
	Fit, ASCII, Empty, WatchLost, AutoPanel bool
	Zoom, Errors, Warnings                  int
	Displayed, FrameRev                     uint64
	Panel                                   string
	Diagnostics, Text                       []string
	MissingBlocks                           bool
	ColoredText                             []string
	Color                                   int
	ContentW, ContentH, OffsetX, OffsetY    int
	DiagIndex, DiagScroll                   int
	KeysIndex, KeysScroll                   int
	Pixels                                  *image.RGBA
	CellW, CellH                            int
}

func New(path, theme string) State {
	return State{Path: path, Theme: theme, Width: 80, Height: 24, Zoom: 100, Fit: true, CellW: 8, CellH: 16}
}

func (s *State) Extent() (int, int, int, int) {
	if s.Mode.Pixel() && s.Pixels != nil {
		return (s.Pixels.Bounds().Dx()*s.Zoom + 99) / 100, (s.Pixels.Bounds().Dy()*s.Zoom + 99) / 100, s.Width * s.CellW, (s.Height - 2) * s.CellH
	}
	return s.ContentW, s.ContentH, s.Width, s.Height - 2
}

func (s *State) Clamp() {
	w, h, vw, vh := s.Extent()
	s.OffsetX = max(0, min(s.OffsetX, w-vw))
	s.OffsetY = max(0, min(s.OffsetY, h-vh))
	s.ClampPanel()
}

func (s *State) ClampPanel() {
	inner := max(1, s.Width-4)
	if len(s.Diagnostics) == 0 {
		s.DiagIndex = 0
		s.DiagScroll = 0
	} else {
		if s.DiagIndex < 0 {
			s.DiagIndex = 0
		}
		if s.DiagIndex >= len(s.Diagnostics) {
			s.DiagIndex = len(s.Diagnostics) - 1
			s.DiagScroll = 0
		}
		maxScroll := max(0, utf8.RuneCountInString(s.Diagnostics[s.DiagIndex])-inner)
		s.DiagScroll = max(0, min(s.DiagScroll, maxScroll))
	}
	keys := keysLines()
	s.KeysIndex = max(0, min(s.KeysIndex, len(keys)-1))
	maxKeysScroll := max(0, utf8.RuneCountInString(keys[s.KeysIndex])-inner)
	s.KeysScroll = max(0, min(s.KeysScroll, maxKeysScroll))
}

func (s *State) FitImage() {
	if s.Fit && s.Mode.Pixel() && s.Pixels != nil {
		s.Zoom = max(10, min(800, min(s.Width*s.CellW*100/s.Pixels.Bounds().Dx(), (s.Height-2)*s.CellH*100/s.Pixels.Bounds().Dy())))
	}
	s.Clamp()
}

func (s *State) Resize(w, h int) {
	_, _, oldW, oldH := s.Extent()
	s.Width = max(20, w)
	s.Height = max(5, h)
	_, _, newW, newH := s.Extent()
	s.OffsetX += oldW/2 - newW/2
	s.OffsetY += oldH/2 - newH/2
	s.FitImage()
}

func (s *State) Key(key string) (bool, bool) {
	if key == "q" || key == "ctrl-c" {
		return false, true
	}
	if s.panKey(key) || s.zoomKey(key) || s.panelKey(key) {
		s.Clamp()
		return false, false
	}
	edit := s.editKey(key)
	s.Clamp()
	return edit, false
}

func (s *State) panelNavKey(key string) bool {
	if s.Panel == "" {
		return false
	}
	inner := max(1, s.Width-4)
	step := max(1, inner/2)
	_, content := panelContent(*s)
	index, scroll := &s.DiagIndex, &s.DiagScroll
	if s.Panel == "keys" {
		index, scroll = &s.KeysIndex, &s.KeysScroll
	}
	*index = max(0, min(*index, len(content)-1))
	maxScroll := max(0, utf8.RuneCountInString(content[*index])-inner)
	switch key {
	case "up", "k":
		if *index > 0 {
			*index--
			*scroll = 0
		}
	case "down", "j":
		if *index+1 < len(content) {
			*index++
			*scroll = 0
		}
	case "left", "h":
		*scroll = max(0, *scroll-step)
	case "right", "l":
		*scroll = min(maxScroll, *scroll+step)
	case "0":
		*index = 0
		*scroll = 0
	default:
		return false
	}
	return true
}

func (s *State) panKey(key string) bool {
	if s.panelNavKey(key) {
		return true
	}
	dx, dy := 1, 1
	if s.Mode.Pixel() {
		dx = s.CellW
		dy = s.CellH
	}
	switch key {
	case "left", "h":
		s.OffsetX -= dx
	case "right", "l":
		s.OffsetX += dx
	case "up", "k":
		s.OffsetY -= dy
	case "down", "j":
		s.OffsetY += dy
	default:
		return false
	}
	return true
}

func (s *State) zoomKey(key string) bool {
	if key == "0" {
		if s.panelNavKey(key) {
			return true
		}
		if s.Mode.Pixel() {
			s.Fit = true
			s.FitImage()
		} else {
			s.OffsetX = 0
			s.OffsetY = 0
		}
		return true
	}
	if key != "+" && key != "-" {
		return false
	}
	if !s.Mode.Pixel() {
		return true
	}
	s.Fit = false
	if key == "+" {
		s.Zoom = min(800, s.Zoom*5/4)
	} else {
		s.Zoom = max(10, s.Zoom*4/5)
	}
	return true
}

func (s *State) panelKey(key string) bool {
	panel := ""
	switch key {
	case "d":
		panel = "diagnostics"
	case "?":
		panel = "keys"
	case "esc":
	default:
		return false
	}
	if s.Panel == panel {
		panel = ""
	}
	s.Panel = panel
	s.AutoPanel = false
	return true
}

func (s *State) editKey(key string) bool {
	switch key {
	case "n", "p":
		return s.blockKey(key)
	case "t":
		s.nextTheme()
	case "c":
		s.ASCII = !s.ASCII
	case "g":
		s.Mode = (s.Mode + 1) % 4
		s.Fit = true
	case "r":
	default:
		return false
	}
	return true
}

func (s *State) blockKey(key string) bool {
	if s.Blocks == 0 {
		return false
	}
	delta := 1
	if key == "p" {
		delta = -1
	}
	s.Block = (s.Block-1+delta+s.Blocks)%s.Blocks + 1
	return true
}

func (s *State) nextTheme() {
	themes := [...]string{"elegant-light", "elegant-dark", "neutral-light", "neutral-dark", "glimmer", "github-light", "github-dark", "catppuccin-latte", "catppuccin-mocha", "nord", "solarized-light", "solarized-dark"}
	next := 0
	for i, theme := range themes {
		if theme == s.Theme {
			next = (i + 1) % len(themes)
		}
	}
	s.Theme = themes[next]
}
