package raster

import (
	"bytes"
	"errors"
	"fmt"
	"image"
	"image/color"
	"image/draw"
	"image/png"
	"math"

	mermaid "github.com/gosuda/elegant-mermaid"
	"github.com/gosuda/elegant-mermaid/internal/gen"
	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/gosuda/elegant-mermaid/internal/scenelink"
	"github.com/gosuda/elegant-mermaid/internal/theme"
	"golang.org/x/image/vector"
)

type Options struct {
	Scale      int
	Background string
}

var (
	ErrPixelsTooLarge = errors.New("raster pixels too large")
	ErrEncode         = errors.New("raster encoding failed")
)

type ErrorKind uint8

const (
	PixelsTooLarge ErrorKind = iota
	Encode
	InvalidConfig
)

type RasterError struct {
	Kind          ErrorKind
	Width, Height int64
	Message       string
}

func (e *RasterError) Error() string {
	switch e.Kind {
	case PixelsTooLarge:
		return fmt.Sprintf("image is too large: %dx%d pixels", e.Width, e.Height)
	case Encode:
		return "PNG encoding failed: " + e.Message
	default:
		return "invalid configuration: " + e.Message
	}
}

func (e *RasterError) Unwrap() error {
	switch e.Kind {
	case PixelsTooLarge:
		return ErrPixelsTooLarge
	case Encode:
		return ErrEncode
	default:
		return mermaid.ErrBadConfig
	}
}

func badConfig(message string) error {
	return &RasterError{Kind: InvalidConfig, Message: message}
}

func PNG(s *mermaid.Scene, o Options) ([]byte, error) {
	if s == nil {
		return nil, badConfig("nil scene")
	}
	value, ok := scenelink.Scene(s)
	if !ok {
		return nil, badConfig("invalid scene")
	}
	return encodeScene(value, o)
}

type RGBAOptions struct {
	Options
	Theme        string
	DefaultTheme string
}

// RGBA renders an owned pixel buffer for terminal compositing.
func RGBA(s *mermaid.Scene, o RGBAOptions) (*image.RGBA, error) {
	if s == nil {
		return nil, badConfig("nil scene")
	}
	value, ok := scenelink.Scene(s)
	if !ok {
		return nil, badConfig("invalid scene")
	}
	return drawScene(value, o)
}

func encodeScene(s scene.Scene, o Options) ([]byte, error) {
	pixels, err := drawScene(s, RGBAOptions{Options: o})
	if err != nil {
		return nil, err
	}
	return EncodePNG(pixels)
}

// EncodePNG encodes a rendered pixel buffer exactly as PNG does.
func EncodePNG(pixels *image.RGBA) ([]byte, error) {
	var out bytes.Buffer
	encoder := png.Encoder{CompressionLevel: png.BestCompression}
	if err := encoder.Encode(&out, pixels); err != nil {
		return nil, &RasterError{Kind: Encode, Message: err.Error()}
	}
	return out.Bytes(), nil
}

func drawScene(s scene.Scene, o RGBAOptions) (*image.RGBA, error) {
	r, err := newRenderer(s, o)
	if err != nil {
		return nil, err
	}
	for _, group := range s.Groups {
		if err := r.group(group); err != nil {
			return nil, err
		}
	}
	return r.image, nil
}

type renderer struct {
	image    *image.RGBA
	theme    theme.Theme
	bg       theme.Colour
	scale    float64
	mask     vector.Rasterizer
	coverage image.Alpha
}

func newRenderer(s scene.Scene, o RGBAOptions) (*renderer, error) {
	if o.Scale == 0 {
		o.Scale = 2
	}
	if o.Scale < 1 || o.Scale > 8 || s.Options.Profile != scene.ProfileVector {
		return nil, badConfig("invalid scale or non-vector profile")
	}
	size, err := pixelSize(s.Canvas, o.Scale)
	if err != nil {
		return nil, err
	}
	t, err := theme.ResolveConfigured(o.Theme, s.Theme, s.ThemeVariables, o.DefaultTheme)
	if err != nil {
		return nil, badConfig(err.Error())
	}
	bg := t.Colour(theme.Background)
	if o.Background != "" {
		bg, err = theme.ParseHex(o.Background)
	}
	if err != nil {
		return nil, badConfig(err.Error())
	}
	r := &renderer{image: image.NewRGBA(image.Rectangle{Max: size}), theme: t, bg: bg, scale: float64(o.Scale) / 64}
	draw.Draw(r.image, r.image.Bounds(), image.NewUniform(rgba(bg, 255)), image.Point{}, draw.Src)
	return r, nil
}

func pixelSize(canvas geom.Size, scale int) (image.Point, error) {
	w, h := (int64(canvas.W)*int64(scale)+63)/64, (int64(canvas.H)*int64(scale)+63)/64
	if w > 16384 || h > 16384 || w*h > 67108864 {
		return image.Point{}, &RasterError{Kind: PixelsTooLarge, Width: w, Height: h}
	}
	if w <= 0 || h <= 0 {
		return image.Point{}, badConfig("empty canvas")
	}
	return image.Pt(int(w), int(h)), nil
}

func rgba(c theme.Colour, alpha uint8) color.NRGBA {
	return color.NRGBA{R: c.R, G: c.G, B: c.B, A: alpha}
}

func (r *renderer) group(g *scene.Group) error {
	if g == nil {
		return badConfig("nil group")
	}
	for _, p := range g.Items {
		if plate := scenelink.TintPlate(g, p, &r.theme, r.bg); plate != nil {
			if err := r.primitive(plate); err != nil {
				return err
			}
		}
		if err := r.primitive(p); err != nil {
			return err
		}
		if center := scenelink.FlowCenterline(p, &r.theme, r.bg); center != nil {
			if err := r.flowCenterline(p, center); err != nil {
				return err
			}
		}
	}
	return nil
}

func (r *renderer) maskAlpha() *image.Alpha {
	b := r.mask.Bounds()
	alpha := image.NewAlpha(b)
	r.mask.DrawOp = draw.Src
	r.mask.Draw(alpha, b, image.Opaque, image.Point{})
	r.mask.DrawOp = draw.Over
	return alpha
}

func (r *renderer) rasterizedAlpha(contours []contour, rows image.Rectangle) *image.Alpha {
	r.rasterize(contours, rows)
	return r.maskAlpha()
}

func (r *renderer) rasterizeRibbon(contours []contour) (image.Rectangle, bool) {
	rows := r.coverageRows(contours)
	if rows.Empty() {
		return rows, false
	}
	r.rasterize(contours, rows)
	if rows.Max.Y < r.image.Bounds().Max.Y && r.hasCoverageTail() {
		rows = r.image.Bounds()
		r.rasterize(contours, rows)
	}
	return rows, true
}

func multiplyAlpha(alpha, mask *image.Alpha) {
	for i, a := range alpha.Pix {
		if a != 0 {
			alpha.Pix[i] = uint8((uint16(a)*uint16(mask.Pix[i]) + 127) / 255)
		}
	}
}

func (r *renderer) flowCenterline(ribbonItem scene.Primitive, center *scenelink.Centerline) error {
	ribbon, ok := ribbonItem.(*scene.Path)
	if !ok {
		return nil
	}
	ribbonContours, err := pathContours(ribbon.Commands)
	if err != nil {
		return err
	}
	centerContours, err := pathContours(center.Path.Commands)
	if err != nil {
		return err
	}
	strokePaths := strokeContours(centerContours, width(center.Path.Width), center.Path.Line)
	if len(ribbonContours) == 0 || len(strokePaths) == 0 {
		return nil
	}
	rows, covered := r.rasterizeRibbon(ribbonContours)
	if !covered {
		return nil
	}
	clipAlpha := r.maskAlpha()
	strokeAlpha := r.rasterizedAlpha(strokePaths, rows)
	multiplyAlpha(strokeAlpha, clipAlpha)
	row, err := style(center.Path.Style)
	if err != nil {
		return err
	}
	var ink color.NRGBA
	if center.Explicit {
		ink = color.NRGBA{R: center.Stroke.R, G: center.Stroke.G, B: center.Stroke.B, A: 255}
	} else {
		var err error
		ink, err = r.strokePaint(row.Stroke, center.Path.Series, 255)
		if err != nil {
			return err
		}
	}
	draw.DrawMask(r.image, rows, image.NewUniform(ink), image.Point{}, strokeAlpha, image.Point{}, draw.Over)
	return nil
}

func style(name string) (gen.Style, error) {
	for _, row := range gen.Styles {
		if row.Name == name {
			return row, nil
		}
	}
	return gen.Style{}, badConfig("unknown style " + name)
}

func token(name string, series uint8) (theme.Token, error) {
	if name == "series" {
		return theme.Series0 + theme.Token(series%12), nil
	}
	for t := theme.Background; t <= theme.Success; t++ {
		if t.String() == name {
			return t, nil
		}
	}
	return 0, badConfig("unknown colour " + name)
}

func (r *renderer) fillPaint(name string, series, alpha uint8) (color.NRGBA, error) {
	t, err := token(name, series)
	if err != nil {
		return color.NRGBA{}, err
	}
	return rgba(r.theme.Colour(t), alpha), nil
}

func (r *renderer) strokePaint(name string, series, alpha uint8) (color.NRGBA, error) {
	t, err := token(name, series)
	if err != nil {
		return color.NRGBA{}, err
	}
	return rgba(r.theme.Colour(r.theme.Stroke(t)), alpha), nil
}

func (r *renderer) fill(paths []contour, ink color.NRGBA) {
	rows := r.coverageRows(paths)
	if rows.Empty() {
		return
	}
	r.rasterize(paths, rows)
	if rows.Max.Y < r.image.Bounds().Max.Y && r.hasCoverageTail() {
		rows = r.image.Bounds()
		r.rasterize(paths, rows)
	}
	r.mask.Draw(r.image, rows, image.NewUniform(ink), image.Point{})
}

func (r *renderer) rasterize(paths []contour, rows image.Rectangle) {
	r.mask.Reset(rows.Dx(), rows.Dy())
	for _, path := range paths {
		r.addContour(path.points, float32(rows.Min.Y))
	}
}

func (r *renderer) hasCoverageTail() bool {
	b := r.mask.Bounds()
	n := b.Dx() * b.Dy()
	if cap(r.coverage.Pix) < n {
		r.coverage.Pix = make([]byte, n)
	}
	r.coverage.Pix = r.coverage.Pix[:n]
	r.coverage.Rect = b
	r.coverage.Stride = b.Dx()
	r.mask.DrawOp = draw.Src
	r.mask.Draw(&r.coverage, b, image.Opaque, image.Point{})
	r.mask.DrawOp = draw.Over
	return r.coverage.Pix[n-1] != 0
}

func (r *renderer) coverageRows(paths []contour) image.Rectangle {
	canvas := r.image.Bounds()
	lo, hi := float32(canvas.Max.Y), float32(canvas.Min.Y)
	for _, path := range paths {
		for _, p := range path.points {
			y := float32(p.y * r.scale)
			lo, hi = min(lo, y), max(hi, y)
		}
	}
	if lo < float32(canvas.Min.Y) || hi > float32(canvas.Max.Y) {
		return canvas
	}
	if hi <= lo {
		return image.Rectangle{}
	}
	const maskLanes = 4
	rows := canvas
	rows.Min.Y = int(lo) &^ (maskLanes - 1)
	tailRow := int(math.Ceil(float64(hi)))
	rows.Max.Y = min(canvas.Max.Y, (tailRow+maskLanes)&^(maskLanes-1))
	const vectorFixedPointLimit = 512
	if canvas.Dx() <= vectorFixedPointLimit && canvas.Dy() > vectorFixedPointLimit && rows.Dy() <= vectorFixedPointLimit {
		return canvas
	}
	return rows
}

func (r *renderer) addContour(points []point, top float32) {
	if len(points) == 0 {
		return
	}
	r.mask.MoveTo(float32(points[0].x*r.scale), float32(points[0].y*r.scale)-top)
	for _, p := range points[1:] {
		r.mask.LineTo(float32(p.x*r.scale), float32(p.y*r.scale)-top)
	}
	r.mask.ClosePath()
}

func constant(name string) int32 {
	for _, row := range gen.LayoutConst {
		if row.Name == "vector."+name {
			return row.Value
		}
	}
	return 0
}
