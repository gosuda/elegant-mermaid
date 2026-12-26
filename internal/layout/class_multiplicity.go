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

func placeClassMultiplicities(in Input, s *scene.Scene) error {
	if !hasAnyClassMult(in) {
		return nil
	}
	profile := in.Profile
	metric := measure.ForRole(measure.RoleLabel)
	if profile == scene.ProfileCell {
		metric = measure.CellMetric()
	}
	metric = metric.WithFontFamily(in.Options.FontFamily)
	lineH := int64(classConstant(profile, "line_h"))
	pad := int64(256)
	if profile == scene.ProfileCell {
		pad = 1
	}

	canvasW, canvasH := int64(s.Canvas.W), int64(s.Canvas.H)
	for _, l := range in.Labels {
		rIdx, isStart, ok := isClassMultLabel(in.Routes, l)
		if !ok || strings.TrimSpace(l.Text) == "" {
			continue
		}
		measured, err := measure.StyledLines(l.Text, math.MaxInt32, metric)
		if err != nil {
			return err
		}
		if len(measured) == 0 {
			continue
		}
		var tw int64
		lineTexts := make([]string, len(measured))
		runs := make([][]scene.Run, len(measured))
		for i, ml := range measured {
			tw = max(tw, int64(ml.Width))
			lineTexts[i] = ml.Text
			runs[i] = make([]scene.Run, len(ml.Runs))
			for j, r := range ml.Runs {
				runs[i][j] = scene.Run{Text: r.Text, Bold: r.Bold, Italic: r.Italic}
			}
		}
		th := int64(max(1, len(measured))) * lineH
		routeID := in.Routes[rIdx].ID
		var placedRoute *scene.Route
		for i := range s.Routes {
			if s.Routes[i].ID == routeID {
				placedRoute = &s.Routes[i]
				break
			}
		}
		if placedRoute == nil || len(placedRoute.Points) < 2 {
			continue
		}
		var tip, adj geom.Point
		var marker string
		if isStart {
			tip, adj = placedRoute.Points[0], placedRoute.Points[1]
			marker = sceneMarker(in.Routes[rIdx].MarkerStart)
		} else {
			last := len(placedRoute.Points) - 1
			tip, adj = placedRoute.Points[last], placedRoute.Points[last-1]
			marker = sceneMarker(in.Routes[rIdx].MarkerEnd)
		}

		chosen, err := chooseClassMultRect(profile, s, tip, adj, marker, tw, th, pad)
		if err != nil {
			return err
		}
		canvasW = max(canvasW, int64(chosen.X)+int64(chosen.W)+pad)
		canvasH = max(canvasH, int64(chosen.Y)+int64(chosen.H)+pad)
		if canvasW > math.MaxInt32 || canvasH > math.MaxInt32 {
			return geom.ErrOverflow
		}
		s.Labels = append(s.Labels, scene.Label{
			ID:    l.ID,
			Owner: l.Owner,
			Text:  l.Text,
			Rect:  chosen,
			Lines: lineTexts,
		})
		for _, g := range s.Groups {
			if g.Role == scene.GroupRoleEdge && g.Owner == routeID {
				g.Items = append(g.Items, &scene.Text{
					Rect:  chosen,
					Role:  scene.TextRoleLabel,
					Size:  14,
					Align: scene.AlignMiddle,
					Style: "text",
					Lines: runs,
				})
				break
			}
		}
	}
	s.Canvas = geom.Size{W: int32(canvasW), H: int32(canvasH)}
	return nil
}

func classMultCandidates(profile scene.Profile, tip, adj geom.Point, marker string, tw, th int64) [][2]int64 {
	tx, ty := int64(tip.X), int64(tip.Y)
	ax, ay := int64(adj.X), int64(adj.Y)
	hasMarker := marker != ""
	out := make([][2]int64, 0, 16)
	if profile == scene.ProfileVector {
		baseAlong := int64(256)
		if hasMarker {
			baseAlong = 640
			if marker == "lollipop" {
				baseAlong = 896
			}
		}
		stepAlong := int64(512)
		if ay == ty {
			rightward := ax >= tx
			for k := range int64(4) {
				off := baseAlong + k*stepAlong
				x := tx + off
				if !rightward {
					x = tx - off - tw
				}
				out = append(out, [2]int64{x, ty - 256 - th}, [2]int64{x, ty + 256}, [2]int64{x, ty - 512 - th}, [2]int64{x, ty + 512})
			}
		} else {
			downward := ay >= ty
			for k := range int64(4) {
				off := baseAlong + k*stepAlong
				y := ty + off
				if !downward {
					y = ty - off - th
				}
				out = append(out, [2]int64{tx + 256, y}, [2]int64{tx - 256 - tw, y}, [2]int64{tx + 512, y}, [2]int64{tx - 512 - tw, y})
			}
		}
		return out
	}

	baseAlong := int64(0)
	if hasMarker {
		baseAlong = 1
	}
	stepAlong := int64(1)
	if ay == ty {
		rightward := ax >= tx
		for k := range int64(4) {
			off := baseAlong + k*stepAlong
			x := tx + off
			if !rightward {
				x = tx - off - tw
			}
			out = append(out, [2]int64{x, ty - th}, [2]int64{x, ty + 1}, [2]int64{x, ty - 1 - th}, [2]int64{x, ty + 2})
		}
	} else {
		downward := ay >= ty
		for k := range int64(4) {
			off := baseAlong + k*stepAlong
			y := ty + off
			if !downward {
				y = ty - off - th
			}
			out = append(out, [2]int64{tx + 1, y}, [2]int64{tx - 1 - tw, y}, [2]int64{tx + 2, y}, [2]int64{tx - 2 - tw, y})
		}
	}
	return out
}

func classMultHardOK(s *scene.Scene, x, y, w, h, pad int64) bool {
	if x < 0 || y < 0 || w < 0 || h < 0 || x+w > math.MaxInt32 || y+h > math.MaxInt32 {
		return false
	}
	for _, b := range s.Boxes {
		bx, by, bw, bh := int64(b.Rect.X), int64(b.Rect.Y), int64(b.Rect.W), int64(b.Rect.H)
		disjoint := x+w <= bx || bx+bw <= x || y+h <= by || by+bh <= y
		if b.Exclusive && !disjoint {
			return false
		}
		if b.Role == scene.RoleGroup && !disjoint {
			strictInside := bx < x && x+w < bx+bw && by < y && y+h < by+bh
			if !strictInside {
				return false
			}
		}
	}
	for _, l := range s.Labels {
		if l.Rect.W <= 0 || l.Rect.H <= 0 {
			continue
		}
		lx, ly, lw, lh := int64(l.Rect.X), int64(l.Rect.Y), int64(l.Rect.W), int64(l.Rect.H)
		if !(x+w+pad <= lx || lx+lw+pad <= x || y+h <= ly || ly+lh <= y) {
			return false
		}
	}
	return true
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
			if !(sx1 < x || x1 < sx0 || sy1 < y || y1 < sy0) {
				return false
			}
		}
	}
	return true
}

func chooseClassMultRect(profile scene.Profile, s *scene.Scene, tip, adj geom.Point, marker string, tw, th, pad int64) (geom.Rect, error) {
	cands := classMultCandidates(profile, tip, adj, marker, tw, th)
	for _, c := range cands {
		if classMultHardOK(s, c[0], c[1], tw, th, pad) && classMultWireOK(profile, s.Routes, c[0], c[1], tw, th) {
			return geom.Rect{X: int32(c[0]), Y: int32(c[1]), W: int32(tw), H: int32(th)}, nil
		}
	}
	for _, c := range cands {
		if classMultHardOK(s, c[0], c[1], tw, th, pad) {
			return geom.Rect{X: int32(c[0]), Y: int32(c[1]), W: int32(tw), H: int32(th)}, nil
		}
	}
	maxRight := int64(s.Canvas.W)
	for _, b := range s.Boxes {
		maxRight = max(maxRight, int64(b.Rect.X)+int64(b.Rect.W))
	}
	fx := maxRight + pad
	fyBase := max(int64(0), int64(tip.Y))
	for k := range int64(len(s.Labels) + 1) {
		fy := fyBase + k*(th+pad)
		if classMultHardOK(s, fx, fy, tw, th, pad) {
			return geom.Rect{X: int32(fx), Y: int32(fy), W: int32(tw), H: int32(th)}, nil
		}
	}
	return geom.Rect{}, geom.ErrOverflow
}
