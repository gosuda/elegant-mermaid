package mermaid

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"math"

	"github.com/gosuda/elegant-mermaid/internal/cells"
	"github.com/gosuda/elegant-mermaid/internal/diag"
	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/icon"
	"github.com/gosuda/elegant-mermaid/internal/layout"
	"github.com/gosuda/elegant-mermaid/internal/layout/layered"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/gosuda/elegant-mermaid/internal/svg"
	"github.com/gosuda/elegant-mermaid/internal/syntax"
	"github.com/gosuda/elegant-mermaid/internal/theme"
)

type Scene struct {
	value  scene.Scene
	config syntax.EffectiveConfig
}

func (s *Scene) Dump() []byte { return s.value.AppendJSON(nil) }

func Layout(ctx context.Context, d *Document, o LayoutOptions) (*Scene, error) {
	s, _, err := LayoutWithDiagnostics(ctx, d, o)
	return s, err
}

func LayoutWithDiagnostics(ctx context.Context, d *Document, o LayoutOptions) (*Scene, []Diagnostic, error) {
	if err := ctx.Err(); err != nil {
		return nil, nil, err
	}
	if err := sourceDocumentError(d); err != nil {
		return nil, nil, err
	}
	options, err := layoutOptions(o)
	if err != nil {
		return nil, nil, err
	}
	config, err := documentConfig(d, o.Config)
	if err != nil {
		return nil, nil, err
	}
	in, err := documentLayoutInput(d, options, config)
	if err != nil {
		return nil, nil, err
	}
	in.IconPacks = iconPacks(o.IconPacks)
	if err := ctx.Err(); err != nil {
		return nil, nil, err
	}
	value, ds, err := layout.Layout(in)
	if cancelled := ctx.Err(); cancelled != nil {
		return nil, nil, cancelled
	}
	if err != nil {
		return nil, nil, renderError(err)
	}
	value.Theme = config.Theme
	value.ThemeVariables = config.ThemeVariables
	ds = append(ds, layout.PlaceIcons(&value, d.diagram.IconRefs(), in.IconPacks)...)
	return &Scene{value: value, config: config}, publicDiagnostics(ds), nil
}

func documentConfig(d *Document, text []byte) (syntax.EffectiveConfig, error) {
	site, err := siteConfig(text)
	if err != nil {
		return syntax.EffectiveConfig{}, err
	}
	config, err := d.diagram.EffectiveConfig(site)
	if err != nil {
		return syntax.EffectiveConfig{}, fmt.Errorf("%w: %v", ErrBadConfig, err)
	}
	for _, diagnostic := range d.diagram.DiagnosticsFor(config) {
		if diagnostic.Severity == diag.SeverityError {
			return syntax.EffectiveConfig{}, fmt.Errorf("%w: document has errors", ErrInvalidDocument)
		}
	}
	return config, nil
}

func sourceDocumentError(d *Document) error {
	if d == nil || d.diagram == nil || d.diagram.HasSourceErrors() {
		return fmt.Errorf("%w: document has errors", ErrInvalidDocument)
	}
	return nil
}

func documentLayoutInput(d *Document, options scene.Options, config syntax.EffectiveConfig) (layout.Input, error) {
	if d.diagram == nil || !d.diagram.Supported() {
		return layout.Input{}, fmt.Errorf("%w: parser and layout for %s are not implemented", ErrInvalidDocument, d.kind.String())
	}
	in, err := d.diagram.InputConfigured(options.Profile, options, config)
	if err != nil {
		return layout.Input{}, renderError(err)
	}
	return in, nil
}

func layoutOptions(o LayoutOptions) (scene.Options, error) {
	if o.Profile > ProfileCell || o.Thoroughness < 0 || o.Thoroughness > 5 || o.MaxWidth < 0 || int64(o.MaxWidth) > math.MaxInt32 {
		return scene.Options{}, fmt.Errorf("%w: invalid layout option", ErrBadConfig)
	}
	if err := validateModelLimits(o.Limits); err != nil {
		return scene.Options{}, err
	}
	if _, err := theme.Resolve(o.Theme); err != nil {
		return scene.Options{}, fmt.Errorf("%w: %v", ErrBadConfig, err)
	}
	if err := validateIconPacks(o.IconPacks); err != nil {
		return scene.Options{}, err
	}
	return scene.Options{Profile: scene.Profile(o.Profile), Thoroughness: int32(o.Thoroughness), MaxWidth: int32(o.MaxWidth), Limits: scene.Limits{MaxNodes: int32(o.Limits.MaxNodes), MaxEdges: int32(o.Limits.MaxEdges), MaxTextBytes: int32(o.Limits.MaxTextBytes)}}, nil
}

func validateModelLimits(l Limits) error {
	for _, v := range []int{l.MaxNodes, l.MaxEdges, l.MaxTextBytes} {
		if v < 0 || int64(v) > math.MaxInt32 {
			return fmt.Errorf("%w: invalid model limit", ErrBadConfig)
		}
	}
	return nil
}

func validateIconPacks(packs []*IconPack) error {
	for _, p := range packs {
		if p == nil || p.pack == nil {
			return fmt.Errorf("%w: nil icon pack", ErrBadConfig)
		}
	}
	return nil
}

func iconPacks(packs []*IconPack) []*icon.Pack {
	out := make([]*icon.Pack, len(packs))
	for i, p := range packs {
		out[i] = p.pack
	}
	return out
}

func siteConfig(config []byte) (syntax.ConfigValue, error) {
	value, err := layout.ParseSiteConfig(config)
	if err != nil {
		return syntax.ConfigValue{}, fmt.Errorf("%w: %v", ErrBadConfig, err)
	}
	return value, nil
}

type classifiedError struct {
	sentinel error
	cause    error
}

func (e *classifiedError) Error() string        { return e.cause.Error() }
func (e *classifiedError) Is(target error) bool { return target == e.sentinel }
func (e *classifiedError) Unwrap() error        { return e.cause }

func renderError(err error) error {
	switch {
	case errors.Is(err, layered.ErrTooLarge):
		return &classifiedError{sentinel: ErrTooLarge, cause: err}
	case errors.Is(err, geom.ErrOverflow):
		return &classifiedError{sentinel: ErrOverflow, cause: err}
	}
	return fmt.Errorf("%w: %v", ErrBadConfig, err)
}

func RenderSVG(ctx context.Context, d *Document, o SVGOptions) ([]byte, error) {
	o.Profile = ProfileVector
	s, err := Layout(ctx, d, o.LayoutOptions)
	if err != nil {
		return nil, err
	}
	var out bytes.Buffer
	opts := svg.Options{Theme: o.Theme, Background: o.Background, Text: svg.TextMode(o.Text), IDPrefix: o.IDPrefix, Kind: d.kind.String(), Title: d.diagram.AccTitle, Description: d.diagram.AccDescr, Look: layout.SceneLook(s.config.Look), FontFamily: s.config.FontFamily, Links: d.diagram.Links()}
	if o.Outlines != nil {
		fonts := o.Outlines.fonts
		opts.Outlines = &fonts
	}
	err = svg.Write(&out, s.value, opts)
	if cancelled := ctx.Err(); cancelled != nil {
		return nil, cancelled
	}
	if err != nil {
		return nil, renderError(err)
	}
	return out.Bytes(), nil
}

func RenderSVGSource(ctx context.Context, src []byte, o SVGOptions) ([]byte, error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	return RenderSVG(ctx, Parse(src), o)
}

func RenderText(ctx context.Context, d *Document, o TextOptions) ([]byte, error) {
	o.Profile = ProfileCell
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if err := sourceDocumentError(d); err != nil {
		return nil, err
	}
	if o.Charset > CharsetASCII || o.Color > ColorTruecolor {
		return nil, fmt.Errorf("%w: invalid text option", ErrBadConfig)
	}
	s, err := Layout(ctx, d, o.LayoutOptions)
	if err != nil {
		return nil, err
	}
	result, err := cells.Render(s.value, cells.Options{Charset: cells.Charset(o.Charset), Color: cells.ColorMode(o.Color), Theme: o.Theme})
	if cancelled := ctx.Err(); cancelled != nil {
		return nil, cancelled
	}
	if err != nil {
		return nil, renderError(err)
	}
	return result.Text, nil
}

func RenderTextSource(ctx context.Context, src []byte, o TextOptions) ([]byte, error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	return RenderText(ctx, Parse(src), o)
}
