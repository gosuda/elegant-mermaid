package layout

import (
	"math"
	"strings"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/measure"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

func isClassMultLabel(routes []Route, l Label) (routeIdx int, isStart bool, ok bool) {
	for i, r := range routes {
		if l.Owner != r.ID {
			continue
		}
		if l.ID == r.ID+".start" {
			return i, true, true
		}
		if l.ID == r.ID+".end" {
			return i, false, true
		}
	}
	return -1, false, false
}

func routeHasClassMult(labels []Label, routeID string) bool {
	startID, endID := routeID+".start", routeID+".end"
	for _, l := range labels {
		if l.Owner == routeID && (l.ID == startID || l.ID == endID) {
			return true
		}
	}
	return false
}

func hasAnyClassMult(in Input) bool {
	for _, l := range in.Labels {
		if _, _, ok := isClassMultLabel(in.Routes, l); ok {
			return true
		}
	}
	return false
}

type classMultText struct {
	width  int64
	height int64
	lines  []string
	runs   [][]scene.Run
}

func classMultMetric(in Input) measure.Metric {
	metric := measure.ForRole(measure.RoleLabel)
	if in.Profile == scene.ProfileCell {
		metric = measure.CellMetric()
	}
	return metric.WithFontFamily(in.Options.FontFamily)
}

func measureClassMult(text string, metric measure.Metric, lineH int64) (classMultText, error) {
	measured, err := measure.StyledLines(text, math.MaxInt32, metric)
	if err != nil {
		return classMultText{}, err
	}
	out := classMultText{
		height: int64(max(1, len(measured))) * lineH,
		lines:  make([]string, len(measured)),
		runs:   make([][]scene.Run, len(measured)),
	}
	for i, ml := range measured {
		out.width = max(out.width, int64(ml.Width))
		out.lines[i] = ml.Text
		out.runs[i] = make([]scene.Run, len(ml.Runs))
		for j, r := range ml.Runs {
			out.runs[i][j] = scene.Run{Text: r.Text, Bold: r.Bold, Italic: r.Italic}
		}
	}
	return out, nil
}

func placedClassRoute(routes []scene.Route, routeID string) *scene.Route {
	for i := range routes {
		if routes[i].ID == routeID {
			return &routes[i]
		}
	}
	return nil
}

func classMultEndpoint(route Route, placed *scene.Route, isStart bool) (geom.Point, geom.Point, string, bool) {
	if placed == nil || len(placed.Points) < 2 {
		return geom.Point{}, geom.Point{}, "", false
	}
	if isStart {
		return placed.Points[0], placed.Points[1], sceneMarker(route.MarkerStart), true
	}
	last := len(placed.Points) - 1
	return placed.Points[last], placed.Points[last-1], sceneMarker(route.MarkerEnd), true
}

func growClassMultCanvas(s *scene.Scene, chosen geom.Rect, canvasW, canvasH, pad int64) (int64, int64, error) {
	canvasW = max(canvasW, int64(chosen.X)+int64(chosen.W)+pad)
	canvasH = max(canvasH, int64(chosen.Y)+int64(chosen.H)+pad)
	if canvasW > math.MaxInt32 || canvasH > math.MaxInt32 {
		return 0, 0, geom.ErrOverflow
	}
	return canvasW, canvasH, nil
}

func appendClassMultLabel(s *scene.Scene, l Label, chosen geom.Rect, text classMultText) {
	s.Labels = append(s.Labels, scene.Label{
		ID:    l.ID,
		Owner: l.Owner,
		Text:  l.Text,
		Rect:  chosen,
		Lines: text.lines,
	})
	for _, g := range s.Groups {
		if g.Role == scene.GroupRoleEdge && g.Owner == l.Owner {
			g.Items = append(g.Items, &scene.Text{
				Rect:  chosen,
				Role:  scene.TextRoleLabel,
				Size:  14,
				Align: scene.AlignMiddle,
				Style: "text",
				Lines: text.runs,
			})
			break
		}
	}
}

func placeClassMultiplicity(in Input, s *scene.Scene, l Label, metric measure.Metric, lineH, pad int64, canvasW, canvasH int64) (int64, int64, error) {
	rIdx, isStart, ok := isClassMultLabel(in.Routes, l)
	if !ok || strings.TrimSpace(l.Text) == "" {
		return canvasW, canvasH, nil
	}
	text, err := measureClassMult(l.Text, metric, lineH)
	if err != nil {
		return 0, 0, err
	}
	if len(text.lines) == 0 {
		return canvasW, canvasH, nil
	}
	routeID := in.Routes[rIdx].ID
	tip, adj, marker, ok := classMultEndpoint(in.Routes[rIdx], placedClassRoute(s.Routes, routeID), isStart)
	if !ok {
		return canvasW, canvasH, nil
	}
	chosen, err := chooseClassMultRect(in.Profile, s, tip, adj, marker, text.width, text.height, pad)
	if err != nil {
		return 0, 0, err
	}
	canvasW, canvasH, err = growClassMultCanvas(s, chosen, canvasW, canvasH, pad)
	if err != nil {
		return 0, 0, err
	}
	appendClassMultLabel(s, l, chosen, text)
	return canvasW, canvasH, nil
}

func placeClassMultiplicities(in Input, s *scene.Scene) error {
	if !hasAnyClassMult(in) {
		return nil
	}
	metric := classMultMetric(in)
	lineH := int64(classConstant(in.Profile, "line_h"))
	pad := int64(256)
	if in.Profile == scene.ProfileCell {
		pad = 1
	}
	canvasW, canvasH := int64(s.Canvas.W), int64(s.Canvas.H)
	var err error
	for _, l := range in.Labels {
		canvasW, canvasH, err = placeClassMultiplicity(in, s, l, metric, lineH, pad, canvasW, canvasH)
		if err != nil {
			return err
		}
	}
	s.Canvas = geom.Size{W: int32(canvasW), H: int32(canvasH)}
	return nil
}

func classHorizontalCandidates(tx, ty, tw, baseAlong, stepAlong int64, rightward bool, yOffsets [4]int64) [][2]int64 {
	out := make([][2]int64, 0, 16)
	for k := range int64(4) {
		off := baseAlong + k*stepAlong
		x := tx + off
		if !rightward {
			x = tx - off - tw
		}
		for _, dy := range yOffsets {
			out = append(out, [2]int64{x, ty + dy})
		}
	}
	return out
}

func classVerticalCandidates(tx, ty, th, baseAlong, stepAlong int64, downward bool, xOffsets [4]int64) [][2]int64 {
	out := make([][2]int64, 0, 16)
	for k := range int64(4) {
		off := baseAlong + k*stepAlong
		y := ty + off
		if !downward {
			y = ty - off - th
		}
		for _, dx := range xOffsets {
			out = append(out, [2]int64{tx + dx, y})
		}
	}
	return out
}

func classVectorCandidates(tip, adj geom.Point, marker string, tw, th int64) [][2]int64 {
	baseAlong := int64(256)
	if marker != "" {
		baseAlong = 640
		if marker == "lollipop" {
			baseAlong = 896
		}
	}
	stepAlong := int64(512)
	if int64(adj.Y) == int64(tip.Y) {
		return classHorizontalCandidates(int64(tip.X), int64(tip.Y), tw, baseAlong, stepAlong, int64(adj.X) >= int64(tip.X), [4]int64{-256 - th, 256, -512 - th, 512})
	}
	return classVerticalCandidates(int64(tip.X), int64(tip.Y), th, baseAlong, stepAlong, int64(adj.Y) >= int64(tip.Y), [4]int64{256, -256 - tw, 512, -512 - tw})
}

func classCellCandidates(tip, adj geom.Point, marker string, tw, th int64) [][2]int64 {
	baseAlong := int64(0)
	if marker != "" {
		baseAlong = 1
	}
	if int64(adj.Y) == int64(tip.Y) {
		return classHorizontalCandidates(int64(tip.X), int64(tip.Y), tw, baseAlong, 1, int64(adj.X) >= int64(tip.X), [4]int64{-th, 1, -1 - th, 2})
	}
	return classVerticalCandidates(int64(tip.X), int64(tip.Y), th, baseAlong, 1, int64(adj.Y) >= int64(tip.Y), [4]int64{1, -1 - tw, 2, -2 - tw})
}

func classMultCandidates(profile scene.Profile, tip, adj geom.Point, marker string, tw, th int64) [][2]int64 {
	if profile == scene.ProfileVector {
		return classVectorCandidates(tip, adj, marker, tw, th)
	}
	return classCellCandidates(tip, adj, marker, tw, th)
}

func rectsOverlap(x, y, w, h, bx, by, bw, bh int64) bool {
	return x+w > bx && bx+bw > x && y+h > by && by+bh > y
}

func classMultStrictlyInside(x, y, w, h, bx, by, bw, bh int64) bool {
	return bx < x && x+w < bx+bw && by < y && y+h < by+bh
}

func classMultBoxAllowed(b scene.Box, x, y, w, h int64) bool {
	bx, by, bw, bh := int64(b.Rect.X), int64(b.Rect.Y), int64(b.Rect.W), int64(b.Rect.H)
	if !rectsOverlap(x, y, w, h, bx, by, bw, bh) {
		return true
	}
	if b.Exclusive {
		return false
	}
	if b.Role != scene.RoleGroup {
		return true
	}
	return classMultStrictlyInside(x, y, w, h, bx, by, bw, bh)
}

func classMultBoxOK(s *scene.Scene, x, y, w, h int64) bool {
	for _, b := range s.Boxes {
		if !classMultBoxAllowed(b, x, y, w, h) {
			return false
		}
	}
	return true
}

func classMultLabelCollision(l scene.Label, x, y, w, h, pad int64) bool {
	lx, ly, lw, lh := int64(l.Rect.X), int64(l.Rect.Y), int64(l.Rect.W), int64(l.Rect.H)
	return x+w+pad > lx && lx+lw+pad > x && y+h > ly && ly+lh > y
}

func classMultLabelOK(s *scene.Scene, x, y, w, h, pad int64) bool {
	for _, l := range s.Labels {
		if l.Rect.W <= 0 || l.Rect.H <= 0 {
			continue
		}
		if classMultLabelCollision(l, x, y, w, h, pad) {
			return false
		}
	}
	return true
}

func classMultHardOK(s *scene.Scene, x, y, w, h, pad int64) bool {
	if x < 0 || y < 0 || w < 0 || h < 0 || x+w > math.MaxInt32 || y+h > math.MaxInt32 {
		return false
	}
	return classMultBoxOK(s, x, y, w, h) && classMultLabelOK(s, x, y, w, h, pad)
}

func classMultWireOK(profile scene.Profile, routes []scene.Route, x, y, w, h int64) bool {
	if w <= 0 || h <= 0 {
		return true
	}
	x1, y1 := x+w, y+h
	if profile == scene.ProfileCell {
		x1, y1 = x+w-1, y+h-1
	}
	for _, rt := range routes {
		for i := 1; i < len(rt.Points); i++ {
			a, b := rt.Points[i-1], rt.Points[i]
			sx0, sx1 := int64(min(a.X, b.X)), int64(max(a.X, b.X))
			sy0, sy1 := int64(min(a.Y, b.Y)), int64(max(a.Y, b.Y))
			if sx1 >= x && x1 >= sx0 && sy1 >= y && y1 >= sy0 {
				return false
			}
		}
	}
	return true
}

func classMultGutterNextY(labels []scene.Label, fx, fy, tw, th, pad int64) int64 {
	next := int64(-1)
	for _, l := range labels {
		if l.Rect.W <= 0 || l.Rect.H <= 0 || !classMultLabelCollision(l, fx, fy, tw, th, pad) {
			continue
		}
		bottom := int64(l.Rect.Y) + int64(l.Rect.H)
		if bottom > fy && bottom > next {
			next = bottom
		}
	}
	return next
}

func classMultGutterRect(s *scene.Scene, tip geom.Point, tw, th, pad int64) (geom.Rect, error) {
	maxRight := int64(s.Canvas.W)
	for _, b := range s.Boxes {
		maxRight = max(maxRight, int64(b.Rect.X)+int64(b.Rect.W))
	}
	fx := maxRight + pad
	fy := max(int64(0), int64(tip.Y))
	for range int64(len(s.Labels) + 1) {
		if classMultHardOK(s, fx, fy, tw, th, pad) {
			return geom.Rect{X: int32(fx), Y: int32(fy), W: int32(tw), H: int32(th)}, nil
		}
		next := classMultGutterNextY(s.Labels, fx, fy, tw, th, pad)
		if next < 0 {
			break
		}
		fy = next
	}
	return geom.Rect{}, geom.ErrOverflow
}

func chooseClassMultRect(profile scene.Profile, s *scene.Scene, tip, adj geom.Point, marker string, tw, th, pad int64) (geom.Rect, error) {
	cands := classMultCandidates(profile, tip, adj, marker, tw, th)
	for _, c := range cands {
		if classMultHardOK(s, c[0], c[1], tw, th, pad) && classMultWireOK(profile, s.Routes, c[0], c[1], tw, th) {
			return geom.Rect{X: int32(c[0]), Y: int32(c[1]), W: int32(tw), H: int32(th)}, nil
		}
	}
	if profile == scene.ProfileVector {
		for _, c := range cands {
			if classMultHardOK(s, c[0], c[1], tw, th, pad) {
				return geom.Rect{X: int32(c[0]), Y: int32(c[1]), W: int32(tw), H: int32(th)}, nil
			}
		}
	}
	return classMultGutterRect(s, tip, tw, th, pad)
}
