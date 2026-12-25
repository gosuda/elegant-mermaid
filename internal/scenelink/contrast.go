package scenelink

import (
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

func tintedOver(fill, bg theme.Colour) theme.Colour {
	blend := func(f, b uint8) uint8 { return uint8((2*int(f) + 3*int(b) + 2) / 5) }
	return theme.Colour{R: blend(fill.R, bg.R), G: blend(fill.G, bg.G), B: blend(fill.B, bg.B)}
}
