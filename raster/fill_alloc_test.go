package raster

import (
	"image"
	"image/color"
	"testing"
)

func TestRepeatedFillsReuseCoverageStorage(t *testing.T) {
	r := renderer{image: image.NewRGBA(image.Rect(0, 0, 960, 500)), scale: 1.0 / 64}
	card := []contour{{points: []point{{64, 6400}, {1280, 6400}, {1280, 7040}, {64, 7040}}, closed: true}}
	ink := color.NRGBA{R: 39, G: 95, B: 137, A: 255}
	allocs := testing.AllocsPerRun(5, func() {
		r.fill(card, ink)
	})
	if got := r.image.RGBAAt(10, 105); got != color.RGBA(ink) {
		t.Fatalf("interior pixel = %v, want %v", got, ink)
	}
	if allocs > 2 {
		t.Fatalf("warmed fill allocates %.0f objects; only the uniform paint and its color should allocate", allocs)
	}
}
