package tui

import (
	"context"
	"fmt"
	"image"
	"os"
	"path/filepath"
	"strings"

	mermaid "github.com/gosuda/elegant-mermaid"
	"github.com/gosuda/elegant-mermaid/internal/fileerr"
	"github.com/gosuda/elegant-mermaid/internal/source"
	"github.com/gosuda/elegant-mermaid/raster"
)

func markdown(path string) bool {
	base := strings.ToLower(filepath.Base(path))
	for _, suffix := range []string{".md", ".markdown", ".mdx"} {
		if strings.HasSuffix(base, suffix) {
			return true
		}
	}
	return false
}

func setSourceBlocks(s *State, src []byte) {
	if !markdown(s.Path) {
		s.Block = 0
		s.Blocks = 0
		return
	}
	s.Blocks = len(mermaid.MarkdownBlocks(src))
	if s.Blocks == 0 {
		s.Block = 0
		return
	}
	if s.Block < 1 {
		s.Block = 1
	}
	s.Block = min(s.Block, s.Blocks)
}

func Render(ctx context.Context, s State, src []byte) State {
	if ctx.Err() != nil {
		return s
	}
	s.Errors = 0
	s.Warnings = 0
	s.Diagnostics = nil
	s.Empty = false
	s.MissingBlocks = false
	host, block, renderSrc, missing := markdownSource(&s, src)
	if missing {
		return missingBlocks(s)
	}
	d := mermaid.Parse(renderSrc)
	s.Kind = "unknown"
	if k, ok := d.Kind(); ok {
		s.Kind = k.String()
	}
	unknown := collectDiagnostics(&s, d, host, block)
	s.ClampPanel()
	if s.Errors > 0 {
		if !s.WatchLost && (unknown || s.FrameRev == 0 && !s.Empty) {
			s.Panel = "diagnostics"
			s.AutoPanel = true
		}
		return s
	}
	return renderFrame(ctx, s, d)
}

func markdownSource(s *State, src []byte) (*source.Index, *mermaid.Block, []byte, bool) {
	if !markdown(s.Path) {
		s.Block = 0
		s.Blocks = 0
		return source.NewIndex(src), nil, src, false
	}
	host := source.NewIndex(src)
	blocks := mermaid.MarkdownBlocks(src)
	s.Blocks = len(blocks)
	if len(blocks) == 0 {
		s.Block = 0
		return nil, nil, nil, true
	}
	if s.Block < 1 {
		s.Block = 1
	}
	s.Block = min(s.Block, s.Blocks)
	block := &blocks[s.Block-1]
	return host, block, block.Source, false
}

func missingBlocks(s State) State {
	s.Kind = "-"
	s.Block = 0
	s.Blocks = 0
	s.Errors = 0
	s.Warnings = 0
	s.Diagnostics = nil
	s.MissingBlocks = true
	s.FrameRev = 0
	s.Text = nil
	s.ColoredText = nil
	s.ContentW = 0
	s.ContentH = 0
	s.OffsetX = 0
	s.OffsetY = 0
	s.Pixels = nil
	s.DiagIndex = 0
	s.DiagScroll = 0
	if s.AutoPanel {
		s.Panel = ""
		s.AutoPanel = false
	}
	return s
}

func collectDiagnostics(s *State, d *mermaid.Document, host *source.Index, block *mermaid.Block) bool {
	unknown := false
	for _, diagnostic := range d.Diagnostics() {
		severity := diagnosticSeverity(s, diagnostic.Severity)
		p := d.Position(diagnostic.Span.Start)
		if block != nil {
			position := host.Position(block.HostOffset(diagnostic.Span.Start))
			p.Line = position.Line
			p.Column = position.Column
		}
		s.Diagnostics = append(s.Diagnostics, fmt.Sprintf("%s %s %d:%d %s", severity, diagnostic.Code, p.Line, p.Column, diagnostic.Message))
		s.Empty = s.Empty || diagnostic.Code == "common/empty-source"
		unknown = unknown || diagnostic.Code == "common/unknown-diagram-kind"
	}
	return unknown
}

func diagnosticSeverity(s *State, severity mermaid.Severity) string {
	switch severity {
	case mermaid.SeverityError:
		s.Errors++
		return "error"
	case mermaid.SeverityWarning:
		s.Warnings++
		return "warning"
	}
	return "info"
}

func renderFrame(ctx context.Context, s State, d *mermaid.Document) State {
	opts := mermaid.LayoutOptions{Theme: s.Theme}
	charset := mermaid.CharsetUnicode
	if s.ASCII {
		charset = mermaid.CharsetASCII
	}
	text, err := mermaid.RenderText(ctx, d, mermaid.TextOptions{LayoutOptions: opts, Charset: charset, Color: mermaid.ColorMode(s.Color)})
	if err == nil && s.Mode.Pixel() {
		s.Pixels, err = renderPixels(ctx, d, opts)
	}
	if err != nil {
		return renderFailure(s, err)
	}
	s.ColoredText = strings.Split(strings.TrimSuffix(string(text), "\n"), "\n")
	s.Text = strings.Split(strings.TrimSuffix(stripSGR(string(text)), "\n"), "\n")
	s.ContentH = len(s.Text)
	s.ContentW = 0
	for _, line := range s.Text {
		s.ContentW = max(s.ContentW, len([]rune(line)))
	}
	s.FrameRev = s.Displayed
	s.FitImage()
	if s.AutoPanel {
		s.Panel = ""
		s.AutoPanel = false
	}
	return s
}

func renderPixels(ctx context.Context, d *mermaid.Document, opts mermaid.LayoutOptions) (*image.RGBA, error) {
	scene, err := mermaid.Layout(ctx, d, opts)
	if err != nil {
		return nil, err
	}
	return raster.RGBA(scene, raster.RGBAOptions{Options: raster.Options{Scale: 2}, Theme: opts.Theme})
}

func renderFailure(s State, err error) State {
	s.Errors++
	s.Diagnostics = append(s.Diagnostics, err.Error())
	s.ClampPanel()
	if s.FrameRev == 0 && !s.WatchLost {
		s.Panel = "diagnostics"
		s.AutoPanel = true
	}
	return s
}

func Read(path string) ([]byte, error) {
	src, err := os.ReadFile(path)
	if err != nil {
		return nil, fileerr.Read(path, err)
	}
	return src, nil
}
