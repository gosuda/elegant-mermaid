package raster

import (
	"bytes"
	"image"
	"image/color"
	"image/draw"
	"testing"

	"golang.org/x/image/vector"
)

type contourPaint struct {
	paths []contour
	ink   color.NRGBA
}

func contourPaints(size image.Point, scale float64) []contourPaint {
	w, h := float64(size.X), float64(size.Y)
	poly := func(pts ...point) contour {
		for i := range pts {
			pts[i].x /= scale
			pts[i].y /= scale
		}
		return contour{points: pts, closed: true}
	}
	rect := func(x0, y0, x1, y1 float64) contour {
		return poly(point{x0, y0}, point{x1, y0}, point{x1, y1}, point{x0, y1})
	}
	hole := poly(point{w * .22, h * .80}, point{w * .42, h * .80}, point{w * .42, h * .68}, point{w * .22, h * .68})
	clipped := rect(-43.5, -31.25, w*.34+12.5, h*.30+6.75)
	pastEdge := poly(point{w*.40 + .25, h - 10.75}, point{w * .78, h - 2.5}, point{w*.86 + .5, h + 18.25})
	strip := rect(w*.55+.375, h-6.25, w*.97, h-.75)
	return []contourPaint{
		{[]contour{rect(10.25, 8.5, w*.62, h*.38), {}, rect(w*.31, h*.52, w*.88, h*.82)}, color.NRGBA{R: 214, G: 88, B: 41, A: 128}},
		{[]contour{poly(point{w*.22 + .25, h*.20 + .75}, point{w * .74, h * .20}, point{w * .66, h * .66}, point{w * .18, h * .60})}, color.NRGBA{R: 31, G: 119, B: 210, A: 96}},
		{[]contour{rect(w*.12, h*.58, w*.52, h*.94), hole}, color.NRGBA{R: 44, G: 171, B: 91, A: 202}},
		{[]contour{clipped, pastEdge, strip, {}}, color.NRGBA{R: 245, G: 196, B: 52, A: 168}},
		{nil, color.NRGBA{R: 90, G: 60, B: 140, A: 111}},
		{[]contour{rect(w*.05+.5, h*.08+.25, w*.30, h*.24), rect(w*.28, h*.70, w*.36, h*.76)}, color.NRGBA{R: 24, G: 24, B: 120, A: 217}},
		{[]contour{poly(point{10, 255.4990234375}, point{290, 295.5}, point{10, 295.5})}, color.NRGBA{R: 23, G: 207, B: 189, A: 255}},
		{[]contour{{points: []point{{8, 32}, {24, 32}, {24, 33554428}, {8, 33554428}}, closed: true}}, color.NRGBA{R: 255, G: 255, B: 255, A: 255}},
		{[]contour{{points: []point{{47, 17}, {81, 807}, {1007, 965}}}}, color.NRGBA{R: 65, G: 70, B: 93, A: 102}},
	}
}

func paintFullCanvas(dst *image.RGBA, batch contourPaint, scale float64) {
	z := vector.NewRasterizer(dst.Bounds().Dx(), dst.Bounds().Dy())
	for _, path := range batch.paths {
		for i, p := range path.points {
			if i == 0 {
				z.MoveTo(float32(p.x*scale), float32(p.y*scale))
			} else {
				z.LineTo(float32(p.x*scale), float32(p.y*scale))
			}
		}
		z.ClosePath()
	}
	z.Draw(dst, dst.Bounds(), image.NewUniform(batch.ink), image.Point{})
}

func TestContourRoundingBelowLastRow(t *testing.T) {
	points := []point{{0, 64}}
	for y := 1; y <= 5; y++ {
		points = append(points, point{10 * 64, float64(y * 64)}, point{310 * 64, float64((y + 1) * 64)})
	}
	points = append(points, point{0, 6 * 64})
	batch := contourPaint{[]contour{{points: points, closed: true}}, color.NRGBA{R: 255, G: 255, B: 255, A: 255}}
	for _, w := range []int{320, 321} {
		bounds := image.Rect(0, 0, w, 16)
		got, want := image.NewRGBA(bounds), image.NewRGBA(bounds)
		draw.Draw(got, bounds, image.Black, image.Point{}, draw.Src)
		draw.Draw(want, bounds, image.Black, image.Point{}, draw.Src)
		r := renderer{image: got, scale: 1.0 / 64}
		r.fill(batch.paths, batch.ink)
		paintFullCanvas(want, batch, r.scale)
		if !bytes.Equal(got.Pix, want.Pix) {
			t.Errorf("width %d: coverage below the polygon at (0,8) = %v, want %v", w, got.RGBAAt(0, 8), want.RGBAAt(0, 8))
		}
	}
}

func TestContourCoverageMatchesFullCanvas(t *testing.T) {
	for _, size := range []image.Point{{X: 16, Y: 16}, {X: 511, Y: 513}, {X: 513, Y: 511}, {X: 512, Y: 512}, {X: 127, Y: 129}} {
		for _, scale := range []int{1, 2, 8} {
			compareContourCoverage(t, size, scale)
		}
	}
}

func compareContourCoverage(t *testing.T, size image.Point, scale int) {
	t.Helper()
	bounds := image.Rectangle{Max: size}
	bg := image.NewUniform(color.NRGBA{R: 37, G: 91, B: 173, A: 255})
	got, want := image.NewRGBA(bounds), image.NewRGBA(bounds)
	draw.Draw(got, bounds, bg, image.Point{}, draw.Src)
	draw.Draw(want, bounds, bg, image.Point{}, draw.Src)
	r := renderer{image: got, scale: float64(scale) / 64}
	for i, batch := range contourPaints(size, r.scale) {
		r.fill(batch.paths, batch.ink)
		paintFullCanvas(want, batch, r.scale)
		if !bytes.Equal(got.Pix, want.Pix) {
			t.Fatalf("canvas %v scale %d: coverage differs after paint %d", size, scale, i)
		}
	}
}
