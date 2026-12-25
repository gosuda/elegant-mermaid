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

func FlowCenterline(item scene.Primitive, t *theme.Theme, bg theme.Colour) *scene.Path {
	path, ok := item.(*scene.Path)
	if !ok || path.Style != "series-flow" || path.Width.Kind != scene.WidthUnits || path.Width.Units <= 0 || len(path.Commands) != 5 {
		return nil
	}
	move, ok := path.Commands[0].(*scene.MoveTo)
	if !ok {
		return nil
	}
	cubic, ok := path.Commands[1].(*scene.CubicTo)
	if !ok {
		return nil
	}
	if _, ok := path.Commands[2].(*scene.LineTo); !ok {
		return nil
	}
	if _, ok := path.Commands[3].(*scene.CubicTo); !ok {
		return nil
	}
	if _, ok := path.Commands[4].(*scene.ClosePath); !ok {
		return nil
	}
	strokeTok := t.Stroke(theme.Series0 + theme.Token(path.Series%12))
	ink := t.Colour(strokeTok)
	if theme.Contrast(tintedOver(ink, bg), bg, 30) {
		return nil
	}
	style := "series-line"
	series := path.Series
	if !theme.Contrast(ink, bg, 30) && theme.Contrast(t.Colour(theme.Foreground), bg, 30) {
		style = "ink-line"
		series = 0
	}
	half := geom.FloorDiv(int64(path.Width.Units), 2)
	var pts [4]geom.Point
	for i, pt := range [4]geom.Point{move.P, cubic.C1, cubic.C2, cubic.P} {
		y := int64(pt.Y) + half
		if y < math.MinInt32 || y > math.MaxInt32 {
			return nil
		}
		pts[i] = geom.Point{X: pt.X, Y: int32(y)}
	}
	return &scene.Path{
		Shape: scene.Shape{
			Style:  style,
			Series: series,
			Width:  scene.Width{Kind: scene.WidthNormal},
			Line:   scene.LineSolid,
		},
		Commands: []scene.Command{
			&scene.MoveTo{P: pts[0]},
			&scene.CubicTo{C1: pts[1], C2: pts[2], P: pts[3]},
		},
	}
}

func tintedOver(fill, bg theme.Colour) theme.Colour {
	blend := func(f, b uint8) uint8 { return uint8((2*int(f) + 3*int(b) + 2) / 5) }
	return theme.Colour{R: blend(fill.R, bg.R), G: blend(fill.G, bg.G), B: blend(fill.B, bg.B)}
}
