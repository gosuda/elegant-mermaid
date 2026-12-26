package scenelink

import (
	"math"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/gosuda/elegant-mermaid/internal/theme"
)

func cardShapeAndRect(item scene.Primitive) (scene.Shape, geom.Rect, bool) {
	switch card := item.(type) {
	case *scene.Rect:
		return card.Shape, card.Rect, true
	case *scene.RoundRect:
		return card.Shape, card.Rect, true
	default:
		return scene.Shape{}, geom.Rect{}, false
	}
}

func rectsOverlap(a, b geom.Rect) bool {
	if a.W <= 0 || a.H <= 0 || b.W <= 0 || b.H <= 0 {
		return false
	}
	return int64(a.X) < int64(b.X)+int64(b.W) &&
		int64(b.X) < int64(a.X)+int64(a.W) &&
		int64(a.Y) < int64(b.Y)+int64(b.H) &&
		int64(b.Y) < int64(a.Y)+int64(a.H)
}

func tintedCardUnder(g *scene.Group, target *scene.Text) (scene.Shape, bool) {
	var matched scene.Shape
	found := false
	for _, entry := range g.Items {
		if entry == target {
			break
		}
		shape, rect, ok := cardShapeAndRect(entry)
		if ok && shape.Style == "series-tint" && rectsOverlap(rect, target.Rect) {
			matched = shape
			found = true
		}
	}
	return matched, found
}

func TintPlate(g *scene.Group, item scene.Primitive, t *theme.Theme, bg theme.Colour) *scene.Rect {
	text, ok := item.(*scene.Text)
	if !ok || (g.Role != scene.GroupRoleNode && g.Role != scene.GroupRoleGroup) {
		return nil
	}
	shape, ok := tintedCardUnder(g, text)
	if !ok {
		return nil
	}
	var token theme.Token
	switch text.Style {
	case "text":
		token = theme.Foreground
	case "text-muted":
		token = theme.Muted
	default:
		return nil
	}
	fill := t.Colour(theme.Series0 + theme.Token(shape.Series%12))
	if theme.Contrast(t.Colour(token), tintedOver(fill, bg), 45) {
		return nil
	}
	return &scene.Rect{Shape: scene.Shape{Style: "plate"}, Rect: text.Rect}
}

func flowRibbon(item scene.Primitive) (*scene.Path, bool) {
	path, ok := item.(*scene.Path)
	if !ok {
		return nil, false
	}
	valid := path.Style == "series-flow" && path.Width.Kind == scene.WidthUnits && path.Width.Units > 0 && len(path.Commands) == 5
	return path, valid
}

func flowRibbonEndpoints(commands []scene.Command) ([4]geom.Point, bool) {
	move, moveOK := commands[0].(*scene.MoveTo)
	cubic, cubicOK := commands[1].(*scene.CubicTo)
	_, line := commands[2].(*scene.LineTo)
	_, reverse := commands[3].(*scene.CubicTo)
	_, closed := commands[4].(*scene.ClosePath)
	if !moveOK || !cubicOK || !line || !reverse || !closed {
		return [4]geom.Point{}, false
	}
	return [4]geom.Point{move.P, cubic.C1, cubic.C2, cubic.P}, true
}

func flowRibbonPoints(item scene.Primitive) (*scene.Path, [4]geom.Point, bool) {
	path, ok := flowRibbon(item)
	if !ok {
		return nil, [4]geom.Point{}, false
	}
	points, ok := flowRibbonEndpoints(path.Commands)
	if !ok {
		return nil, [4]geom.Point{}, false
	}
	return path, points, true
}

type Centerline struct {
	Path     *scene.Path
	Stroke   theme.Colour
	Explicit bool
}

func highContrastInk(bg theme.Colour) theme.Colour {
	l := theme.Luminance(bg) + 3277
	if l*l >= 3277*(65536+3277) {
		return theme.Colour{}
	}
	return theme.Colour{R: 255, G: 255, B: 255}
}

func flowCenterlineShape(path *scene.Path, t *theme.Theme, bg theme.Colour) (scene.Shape, theme.Colour, bool, bool) {
	strokeTok := t.Stroke(theme.Series0 + theme.Token(path.Series%12))
	ink := t.Colour(strokeTok)
	if theme.Contrast(tintedOver(ink, bg), bg, 30) {
		return scene.Shape{}, theme.Colour{}, false, false
	}
	style := "series-line"
	series := path.Series
	explicit := false
	stroke := ink
	if !theme.Contrast(ink, bg, 30) {
		foreground := t.Colour(theme.Foreground)
		if theme.Contrast(foreground, bg, 30) {
			style = "ink-line"
			series = 0
			stroke = foreground
		} else {
			style = "ink-line"
			series = 0
			explicit = true
			stroke = highContrastInk(bg)
		}
	}
	return scene.Shape{
		Style:  style,
		Series: series,
		Width:  scene.Width{Kind: scene.WidthNormal},
		Line:   scene.LineSolid,
	}, stroke, explicit, true
}

func shiftedCenterlinePoints(points [4]geom.Point, widthUnits int32) ([4]geom.Point, bool) {
	half := geom.FloorDiv(int64(widthUnits), 2)
	var pts [4]geom.Point
	for i, pt := range points {
		y := int64(pt.Y) + half
		if y < math.MinInt32 || y > math.MaxInt32 {
			return [4]geom.Point{}, false
		}
		pts[i] = geom.Point{X: pt.X, Y: int32(y)}
	}
	return pts, true
}

func FlowCenterline(item scene.Primitive, t *theme.Theme, bg theme.Colour) *Centerline {
	path, points, ok := flowRibbonPoints(item)
	if !ok {
		return nil
	}
	shape, stroke, explicit, ok := flowCenterlineShape(path, t, bg)
	if !ok {
		return nil
	}
	pts, ok := shiftedCenterlinePoints(points, path.Width.Units)
	if !ok {
		return nil
	}
	return &Centerline{
		Path: &scene.Path{
			Shape: shape,
			Commands: []scene.Command{
				&scene.MoveTo{P: pts[0]},
				&scene.CubicTo{C1: pts[1], C2: pts[2], P: pts[3]},
			},
		},
		Stroke:   stroke,
		Explicit: explicit,
	}
}

func tintedOver(fill, bg theme.Colour) theme.Colour {
	blend := func(f, b uint8) uint8 { return uint8((2*int(f) + 3*int(b) + 2) / 5) }
	return theme.Colour{R: blend(fill.R, bg.R), G: blend(fill.G, bg.G), B: blend(fill.B, bg.B)}
}
