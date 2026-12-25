package scenelink

import (
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/gosuda/elegant-mermaid/internal/theme"
)

func TestTintPlateFindsBranchCardAfterLeadingLine(t *testing.T) {
	lane := &scene.Polyline{
		Shape:  scene.Shape{Style: "series-line", Series: 0},
		Points: []geom.Point{{X: 1280, Y: 2560}, {X: 12800, Y: 2560}},
	}
	card := &scene.RoundRect{
		Shape: scene.Shape{Style: "series-tint", Series: 0},
		Rect:  geom.Rect{X: 640, Y: 640, W: 5120, H: 1920},
		R:     256,
	}
	label := &scene.Text{
		Rect:  geom.Rect{X: 1280, Y: 960, W: 3840, H: 1280},
		Role:  scene.TextRoleLabel,
		Size:  14,
		Style: "text",
		Lines: [][]scene.Run{{{Text: "main"}}},
	}
	outside := &scene.Text{
		Rect:  geom.Rect{X: 7680, Y: 960, W: 2560, H: 1280},
		Role:  scene.TextRoleLabel,
		Size:  14,
		Style: "text",
		Lines: [][]scene.Run{{{Text: "commit"}}},
	}
	group := &scene.Group{
		Role:  scene.GroupRoleGroup,
		Items: []scene.Primitive{lane, card, label, outside},
	}

	nord, err := theme.Resolve("nord")
	if err != nil {
		t.Fatal(err)
	}
	plate := TintPlate(group, label, &nord, nord.Colour(theme.Background))
	if plate == nil {
		t.Fatal("expected Nord branch 0 label to receive a contrast plate")
	}
	if plate.Style != "plate" || plate.Rect != label.Rect {
		t.Fatalf("unexpected plate: %+v", plate)
	}
	if got := TintPlate(group, outside, &nord, nord.Colour(theme.Background)); got != nil {
		t.Fatalf("expected label outside tinted card to receive no plate, got %+v", got)
	}

	light, err := theme.Resolve("elegant-light")
	if err != nil {
		t.Fatal(err)
	}
	if got := TintPlate(group, label, &light, light.Colour(theme.Background)); got != nil {
		t.Fatalf("expected elegant-light control to need no plate, got %+v", got)
	}
}

func TestTintPlateMatchesMostRecentOverlappingCard(t *testing.T) {
	first := &scene.Rect{
		Shape: scene.Shape{Style: "series-tint", Series: 1},
		Rect:  geom.Rect{X: 0, Y: 0, W: 4000, H: 2000},
	}
	second := &scene.RoundRect{
		Shape: scene.Shape{Style: "series-tint", Series: 0},
		Rect:  geom.Rect{X: 5000, Y: 0, W: 4000, H: 2000},
		R:     128,
	}
	firstLabel := &scene.Text{
		Rect:  geom.Rect{X: 500, Y: 400, W: 2000, H: 1000},
		Role:  scene.TextRoleLabel,
		Size:  14,
		Style: "text",
		Lines: [][]scene.Run{{{Text: "one"}}},
	}
	secondLabel := &scene.Text{
		Rect:  geom.Rect{X: 5500, Y: 400, W: 2000, H: 1000},
		Role:  scene.TextRoleLabel,
		Size:  14,
		Style: "text",
		Lines: [][]scene.Run{{{Text: "two"}}},
	}
	group := &scene.Group{
		Role:  scene.GroupRoleNode,
		Items: []scene.Primitive{first, firstLabel, second, secondLabel},
	}

	nord, err := theme.Resolve("nord")
	if err != nil {
		t.Fatal(err)
	}
	bg := nord.Colour(theme.Background)
	if got := TintPlate(group, firstLabel, &nord, bg); got != nil {
		t.Fatalf("Nord series 1 passes 4.5:1 and should not emit a plate, got %+v", got)
	}
	if got := TintPlate(group, secondLabel, &nord, bg); got == nil {
		t.Fatal("Nord series 0 falls below 4.5:1 and should emit a plate")
	}
}
