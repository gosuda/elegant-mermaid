package layout

import (
	"slices"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

func shortenSwimlaneBoundaries(in Input, s *scene.Scene, axis laneAxis, slot int64) {
	if s.Options.Profile != scene.ProfileVector || slot <= 0 {
		return
	}
	gutter := max(int64(1), slot/3)
	meanExtent := swimlaneMeanNodeExtent(s.Boxes)
	bendWeight := 2 * meanExtent
	crossWeight := 10 * bendWeight

	trial := cloneSceneRoutesAndGroups(*s)
	other := axis.other()

	var baseObstacles []obstacle
	for i := range trial.Boxes {
		b := &trial.Boxes[i]
		if b.Exclusive {
			baseObstacles = append(baseObstacles, newObstacle(axis, b.Rect))
		}
	}
	for _, group := range trial.Groups {
		if group.Role != scene.GroupRoleGroup {
			continue
		}
		for _, item := range group.Items {
			if text, ok := item.(*scene.Text); ok && text.Rect.W > 0 && text.Rect.H > 0 {
				baseObstacles = append(baseObstacles, newObstacle(axis, text.Rect).padded(gutter))
			}
		}
	}
	for i := range trial.Labels {
		l := &trial.Labels[i]
		if l.Rect.W > 0 && l.Rect.H > 0 {
			baseObstacles = append(baseObstacles, newObstacle(axis, l.Rect).padded(gutter))
		}
	}

	changed := false
	for pass := 0; pass < 2; pass++ {
		for idx := range trial.Routes {
			r := &trial.Routes[idx]
			if !r.Orthogonal || r.From == r.To || len(r.Points) < 4 {
				continue
			}
			fromLane, okF := laneOf(in, r.From)
			toLane, okT := laneOf(in, r.To)
			if (okF && okT && fromLane == toLane) || (!okF && !okT) {
				continue
			}
			curCross := crossingsAgainstScene(trial.Routes, idx, r.Points)
			curBends := countOrthoBends(r.Points)
			if curCross == 0 && curBends <= 2 {
				continue
			}
			fi, ti := sceneBoxIndex(&trial, r.From), sceneBoxIndex(&trial, r.To)
			if fi < 0 || ti < 0 {
				continue
			}
			fb, tb := trial.Boxes[fi].Rect, trial.Boxes[ti].Rect
			p, q := r.Points[0], r.Points[len(r.Points)-1]
			pCross, qCross := int64(*axis.point(&p)), int64(*axis.point(&q))
			pRank, qRank := int64(*other.point(&p)), int64(*other.point(&q))
			leaveDir := int64(-1)
			if 2*pRank >= 2*int64(*other.start(&fb))+int64(*other.length(&fb)) {
				leaveDir = 1
			}
			enterDir := int64(-1)
			if 2*qRank >= 2*int64(*other.start(&tb))+int64(*other.length(&tb)) {
				enterDir = 1
			}
			entry := gridPoint{cross: pCross, rank: pRank + leaveDir*slot}
			exit := gridPoint{cross: qCross, rank: qRank + enterDir*slot}
			startMove, endMove := moveRankUp, moveRankDown
			if leaveDir < 0 {
				startMove = moveRankDown
			}
			if enterDir < 0 {
				endMove = moveRankUp
			}

			var reserved []reservation
			for j := range trial.Routes {
				if j == idx {
					continue
				}
				shared := sharesEnd(r, &trial.Routes[j])
				pts := trial.Routes[j].Points
				for k := 1; k < len(pts); k++ {
					a := gridPoint{cross: int64(*axis.point(&pts[k-1])), rank: int64(*other.point(&pts[k-1]))}
					b := gridPoint{cross: int64(*axis.point(&pts[k])), rank: int64(*other.point(&pts[k]))}
					reserved = appendReservation(reserved, a, b, shared)
				}
			}

			curScore := curCross*crossWeight + int64(curBends)*bendWeight + manhattanLen(r.Points)
			var bestPts []geom.Point
			bestCross, bestScore := curCross, curScore

			for _, inflate := range [...]int64{gutter, 2 * gutter, 0} {
				grid := newBoundarySlotGrid(baseObstacles, reserved, inflate, slot, entry, exit)
				grid.hard = true
				grid.crossCost = crossWeight
				search := routeSearch{
					grid:      grid,
					start:     grid.vertex(entry),
					goal:      grid.vertex(exit),
					startMove: startMove,
					endMove:   endMove,
					bend:      bendWeight,
				}
				vertices, err := search.run()
				if err != nil || len(vertices) == 0 {
					continue
				}
				cand, ok := swimlaneGridPolyline(axis, grid, vertices, p, q)
				if !ok || !swimlaneCandHardClear(&trial, idx, cand, grid, axis) {
					continue
				}
				cCross := crossingsAgainstScene(trial.Routes, idx, cand)
				cBends := countOrthoBends(cand)
				cScore := cCross*crossWeight + int64(cBends)*bendWeight + manhattanLen(cand)
				if cCross <= bestCross && cScore < bestScore {
					bestPts = cand
					bestCross, bestScore = cCross, cScore
				}
			}
			if bestPts != nil {
				prev := r.Points
				r.Points = bestPts
				retargetEdgeItems(&trial, r.ID, prev, bestPts)
				changed = true
			}
		}
	}
	if !changed {
		return
	}
	afterM, err := scene.MeasureMetrics(&trial.Dump, 0)
	if err != nil || !afterM.HardOK {
		return
	}
	beforeCross, beforeBends, beforeLen := swimlaneRouteTotals(s.Routes)
	afterCross, afterBends, afterLen := swimlaneRouteTotals(trial.Routes)
	beforeScore := beforeCross*crossWeight + int64(beforeBends)*bendWeight + beforeLen
	afterScore := afterCross*crossWeight + int64(afterBends)*bendWeight + afterLen
	if afterCross <= beforeCross && (afterCross < beforeCross || afterScore < beforeScore) {
		*s = trial
	}
}

func swimlaneMeanNodeExtent(boxes []scene.Box) int64 {
	var nodes, sum int64
	for i := range boxes {
		if boxes[i].Role == scene.RoleNode {
			nodes++
			sum += (int64(boxes[i].Rect.W) + int64(boxes[i].Rect.H)) / 2
		}
	}
	if nodes == 0 {
		return 1024
	}
	return max(int64(1), sum/nodes)
}

func newBoundarySlotGrid(obstacles []obstacle, reserved []reservation, inflate, slot int64, entry, exit gridPoint) *routeGrid {
	g := newRouteGrid(obstacles, reserved, inflate, entry, exit)
	// Add intermediate free boundary slots between entry and exit along both axes.
	loR, hiR := min(entry.rank, exit.rank), max(entry.rank, exit.rank)
	if hiR-loR > 2*slot {
		step := max(slot, (hiR-loR)/12)
		for v := loR + step; v < hiR; v += step {
			g.rank = append(g.rank, v)
		}
	}
	loC, hiC := min(entry.cross, exit.cross), max(entry.cross, exit.cross)
	if hiC-loC > 2*slot {
		step := max(slot, (hiC-loC)/12)
		for v := loC + step; v < hiC; v += step {
			g.cross = append(g.cross, v)
		}
	}
	slices.Sort(g.cross)
	g.cross = slices.Compact(g.cross)
	slices.Sort(g.rank)
	g.rank = slices.Compact(g.rank)
	return g
}

func swimlaneGridPolyline(axis laneAxis, grid *routeGrid, vertices []int, source, target geom.Point) ([]geom.Point, bool) {
	raw := make([]geom.Point, 0, len(vertices)+2)
	raw = append(raw, source)
	for _, v := range vertices {
		pt := grid.point(v)
		cross, err1 := laneNarrow(pt.cross)
		rank, err2 := laneNarrow(pt.rank)
		if err1 != nil || err2 != nil {
			return nil, false
		}
		raw = append(raw, axis.at(cross, rank))
	}
	raw = append(raw, target)
	return simplifyPolyline(raw), true
}

func swimlaneCandHardClear(s *scene.Scene, idx int, pts []geom.Point, grid *routeGrid, axis laneAxis) bool {
	if !isOrthoPolyline(pts) || !pointsBounded(pts) {
		return false
	}
	other := axis.other()
	for i := 1; i < len(pts); i++ {
		a := gridPoint{cross: int64(*axis.point(&pts[i-1])), rank: int64(*other.point(&pts[i-1]))}
		b := gridPoint{cross: int64(*axis.point(&pts[i])), rank: int64(*other.point(&pts[i]))}
		if !grid.free(a, b) {
			return false
		}
	}
	r := &s.Routes[idx]
	for i := range s.Boxes {
		b := &s.Boxes[i]
		if !b.Exclusive || b.ID == r.From || b.ID == r.To || inRouteScope(s.Boxes, r.From, r.To, b.ID) {
			continue
		}
		if polylineHitsRectOpen(pts, b.Rect) {
			return false
		}
	}
	return true
}

func swimlaneRouteTotals(routes []scene.Route) (crossings int64, bends int, length int64) {
	for i := range routes {
		bends += countOrthoBends(routes[i].Points)
		length += manhattanLen(routes[i].Points)
		for j := range i {
			crossings += polylineCrossCount(routes[i].Points, routes[j].Points)
		}
	}
	return crossings, bends, length
}
