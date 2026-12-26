package scenelink

import (
	"testing"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/gosuda/elegant-mermaid/internal/theme"
)

func TestHighContrastInkUsesActualCanvasContrast(t *testing.T) {
	canvas, err := theme.ParseHex("#a0a0a0")
	if err != nil {
		t.Fatal(err)
	}
	ink := highContrastInk(canvas)
	if !theme.Contrast(ink, canvas, 30) {
		t.Fatalf("fallback ink %s failed 3:1 against canvas %s", ink.Hex(), canvas.Hex())
	}
}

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

func TestFlowCenterlineCoversFaintRibbonsAcrossThemes(t *testing.T) {
	ribbonFor := func(series uint8, width int32) *scene.Path {
		return &scene.Path{
			Shape: scene.Shape{
				Style:  "series-flow",
				Series: series,
				Width:  scene.Width{Kind: scene.WidthUnits, Units: width},
			},
			Commands: []scene.Command{
				&scene.MoveTo{P: geom.Point{X: 640, Y: 1000}},
				&scene.CubicTo{
					C1: geom.Point{X: 3200, Y: 1000},
					C2: geom.Point{X: 3200, Y: 2000},
					P:  geom.Point{X: 5760, Y: 2000},
				},
				&scene.LineTo{P: geom.Point{X: 5760, Y: 2000 + width}},
				&scene.CubicTo{
					C1: geom.Point{X: 3200, Y: 2000 + width},
					C2: geom.Point{X: 3200, Y: 1000 + width},
					P:  geom.Point{X: 640, Y: 1000 + width},
				},
				&scene.ClosePath{},
			},
		}
	}

	light, err := theme.Resolve("elegant-light")
	if err != nil {
		t.Fatal(err)
	}
	lightBG := light.Colour(theme.Background)
	for s := range uint8(12) {
		center := FlowCenterline(ribbonFor(s, 65), &light, lightBG)
		if center == nil {
			t.Fatalf("elegant-light series %d should emit a flow centerline", s)
		}
		ink := light.Colour(light.Stroke(theme.Series0 + theme.Token(s)))
		if !theme.Contrast(ink, lightBG, 30) {
			t.Fatalf("elegant-light series %d centerline failed 3:1 against canvas", s)
		}
	}

	dark, err := theme.Resolve("elegant-dark")
	if err != nil {
		t.Fatal(err)
	}
	darkBG := dark.Colour(theme.Background)
	count := 0
	for s := range uint8(12) {
		if FlowCenterline(ribbonFor(s, 64), &dark, darkBG) != nil {
			count++
		}
	}
	if count != 11 {
		t.Fatalf("expected 11 of 12 elegant-dark series to emit a flow centerline, got %d", count)
	}
	if got := FlowCenterline(ribbonFor(0, 0), &light, lightBG); got != nil {
		t.Fatalf("zero-width ribbon must not emit a centerline: %+v", got)
	}
}
