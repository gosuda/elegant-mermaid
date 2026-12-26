package raster

import (
	"image"
	"testing"

	mermaid "github.com/gosuda/elegant-mermaid"
	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
	"github.com/gosuda/elegant-mermaid/internal/theme"
)

func sankeyThinRibbonScene() scene.Scene {
	const width = int32(64)
	ribbon := &scene.Path{
		Shape: scene.Shape{
			Style:  "series-flow",
			Series: 0,
			Width:  scene.Width{Kind: scene.WidthUnits, Units: width},
		},
		Commands: []scene.Command{
			&scene.MoveTo{P: geom.Point{X: 640, Y: 1280}},
			&scene.CubicTo{
				C1: geom.Point{X: 1920, Y: 1280},
				C2: geom.Point{X: 1920, Y: 1280},
				P:  geom.Point{X: 3200, Y: 1280},
			},
			&scene.LineTo{P: geom.Point{X: 3200, Y: 1280 + width}},
			&scene.CubicTo{
				C1: geom.Point{X: 1920, Y: 1280 + width},
				C2: geom.Point{X: 1920, Y: 1280 + width},
				P:  geom.Point{X: 640, Y: 1280 + width},
			},
			&scene.ClosePath{},
		},
	}
	return scene.Scene{
		Dump:   scene.Dump{Canvas: geom.Size{W: 3840, H: 2560}},
		Groups: []*scene.Group{{Role: scene.GroupRoleEdge, Owner: "l0", Items: []scene.Primitive{ribbon}}},
	}
}

func assertThinRibbonCenterlineTheme(t *testing.T, s scene.Scene, themeName string) {
	t.Helper()
	pixels, err := drawScene(s, RGBAOptions{
		Options: Options{Scale: 1},
		Theme:   themeName,
	})
	if err != nil {
		t.Fatal(err)
	}
	palette, err := theme.Resolve(themeName)
	if err != nil {
		t.Fatal(err)
	}
	bg := palette.Colour(theme.Background)
	center := pixels.RGBAAt(30, 20)
	centerColour := theme.Colour{R: center.R, G: center.G, B: center.B}
	if !theme.Contrast(centerColour, bg, 30) {
		t.Fatalf("%s: thin Sankey ribbon center pixel %s failed 3:1 against %s", themeName, centerColour.Hex(), bg.Hex())
	}
	assertThinRibbonClipPixels(t, pixels, themeName)
}

func assertThinRibbonClipPixels(t *testing.T, pixels *image.RGBA, themeName string) {
	t.Helper()
	above := pixels.RGBAAt(30, 18)
	below := pixels.RGBAAt(30, 22)
	before := pixels.RGBAAt(8, 20)
	after := pixels.RGBAAt(52, 20)
	bgRGBA := pixels.RGBAAt(0, 0)
	if above != bgRGBA || below != bgRGBA || before != bgRGBA || after != bgRGBA {
		t.Fatalf("%s: clipped centerline leaked outside ribbon bounds", themeName)
	}
}

func TestSankeyThinRibbonReachesThreeToOneContrastWithoutWidening(t *testing.T) {
	s := sankeyThinRibbonScene()
	for _, themeName := range []string{"elegant-light", "elegant-dark"} {
		assertThinRibbonCenterlineTheme(t, s, themeName)
	}

	doc := mermaid.Parse([]byte("sankey\nA,B,100\nA,C,1\nB,D,60\nC,D,1\n"))
	sc, err := mermaid.Layout(t.Context(), doc, mermaid.LayoutOptions{})
	if err != nil {
		t.Fatal(err)
	}
	if _, err := PNG(sc, Options{Scale: 2}); err != nil {
		t.Fatal(err)
	}
}

func TestSankeyFallbackCenterlineContrastOnCustomCanvas(t *testing.T) {
	pixels, err := drawScene(sankeyThinRibbonScene(), RGBAOptions{
		Options: Options{Scale: 1, Background: "#60646c"},
		Theme:   "elegant-light",
	})
	if err != nil {
		t.Fatal(err)
	}
	canvas, err := theme.ParseHex("#60646c")
	if err != nil {
		t.Fatal(err)
	}
	center := pixels.RGBAAt(30, 20)
	centerColour := theme.Colour{R: center.R, G: center.G, B: center.B}
	if !theme.Contrast(centerColour, canvas, 30) {
		t.Fatalf("custom canvas center pixel %s failed 3:1 against %s", centerColour.Hex(), canvas.Hex())
	}
}
