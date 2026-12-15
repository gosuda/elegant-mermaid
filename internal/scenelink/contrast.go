package scenelink

import (
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/gosuda/elegant-mermaid/internal/theme"
)

func cardShape(item scene.Primitive) scene.Shape {
	switch card := item.(type) {
	case *scene.Rect:
		return card.Shape
	case *scene.RoundRect:
		return card.Shape
	default:
		return scene.Shape{}
	}
}

func TintPlate(g *scene.Group, item scene.Primitive, t *theme.Theme, bg theme.Colour) *scene.Rect {
	text, ok := item.(*scene.Text)
	if !ok || (g.Role != scene.GroupRoleNode && g.Role != scene.GroupRoleGroup) {
		return nil
	}
	shape := cardShape(g.Items[0])
	if shape.Style != "series-tint" {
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
