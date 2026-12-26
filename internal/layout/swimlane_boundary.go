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
	baseObstacles := swimlaneBaseObstacles(&trial, axis, gutter)

	if !improveSwimlaneBoundaryRoutes(in, &trial, baseObstacles, axis, slot, gutter, bendWeight, crossWeight) {
		return
	}
	afterM, err := scene.MeasureMetrics(&trial.Dump, 0)
	if err != nil || !afterM.HardOK {
		return
	}
	if swimlaneBoundaryTotalsImprove(s.Routes, trial.Routes, bendWeight, crossWeight) {
		*s = trial
	}
}

func improveSwimlaneBoundaryRoutes(in Input, trial *scene.Scene, baseObstacles []obstacle, axis laneAxis, slot, gutter, bendWeight, crossWeight int64) bool {
	changed := false
	for pass := 0; pass < 2; pass++ {
		for idx := range trial.Routes {
			if improveSwimlaneBoundaryRoute(in, trial, idx, baseObstacles, axis, slot, gutter, bendWeight, crossWeight) {
				changed = true
			}
		}
	}
	return changed
}

func swimlaneBoundaryTotalsImprove(before, after []scene.Route, bendWeight, crossWeight int64) bool {
	beforeCross, beforeBends, beforeLen := swimlaneRouteTotals(before)
	afterCross, afterBends, afterLen := swimlaneRouteTotals(after)
	beforeScore := beforeCross*crossWeight + int64(beforeBends)*bendWeight + beforeLen
	afterScore := afterCross*crossWeight + int64(afterBends)*bendWeight + afterLen
	return afterCross <= beforeCross && (afterCross < beforeCross || afterScore < beforeScore)
}

func swimlaneBaseObstacles(trial *scene.Scene, axis laneAxis, gutter int64) []obstacle {
	baseObstacles := swimlaneBoxObstacles(trial, axis)
	baseObstacles = append(baseObstacles, swimlaneGroupTextObstacles(trial, axis, gutter)...)
	return append(baseObstacles, swimlaneLabelObstacles(trial, axis, gutter)...)
}

func swimlaneBoxObstacles(trial *scene.Scene, axis laneAxis) []obstacle {
	var out []obstacle
	for i := range trial.Boxes {
		if trial.Boxes[i].Exclusive {
			out = append(out, newObstacle(axis, trial.Boxes[i].Rect))
		}
	}
	return out
}

func swimlaneGroupTextObstacles(trial *scene.Scene, axis laneAxis, gutter int64) []obstacle {
	var out []obstacle
	for _, group := range trial.Groups {
		if group.Role != scene.GroupRoleGroup {
			continue
		}
		for _, item := range group.Items {
			if text, ok := item.(*scene.Text); ok && text.Rect.W > 0 && text.Rect.H > 0 {
				out = append(out, newObstacle(axis, text.Rect).padded(gutter))
			}
		}
	}
	return out
}

func swimlaneLabelObstacles(trial *scene.Scene, axis laneAxis, gutter int64) []obstacle {
	var out []obstacle
	for i := range trial.Labels {
		l := &trial.Labels[i]
		if l.Rect.W > 0 && l.Rect.H > 0 {
			out = append(out, newObstacle(axis, l.Rect).padded(gutter))
		}
	}
	return out
}

type swimlaneEndpointPlan struct {
	entry     gridPoint
	exit      gridPoint
	startMove int
	endMove   int
}

func improveSwimlaneBoundaryRoute(in Input, trial *scene.Scene, idx int, baseObstacles []obstacle, axis laneAxis, slot, gutter, bendWeight, crossWeight int64) bool {
	r := &trial.Routes[idx]
	if !swimlaneBoundaryRouteEligible(in, trial, idx) {
		return false
	}
	curCross := crossingsAgainstScene(trial.Routes, idx, r.Points)
	curBends := countOrthoBends(r.Points)
	if curCross == 0 && curBends <= 2 {
		return false
	}
	fi, ti := sceneBoxIndex(trial, r.From), sceneBoxIndex(trial, r.To)
	if fi < 0 || ti < 0 {
		return false
	}
	plan := swimlaneEndpointPlanFor(axis, trial.Boxes[fi].Rect, trial.Boxes[ti].Rect, r.Points[0], r.Points[len(r.Points)-1], slot)
	reserved := swimlaneReservedSegments(trial, idx, axis)
	curScore := curCross*crossWeight + int64(curBends)*bendWeight + manhattanLen(r.Points)
	bestPts, ok := bestSwimlaneBoundaryCandidate(trial, idx, r.Points, baseObstacles, reserved, plan, axis, slot, gutter, bendWeight, crossWeight, curCross, curScore)
	if !ok {
		return false
	}
	prev := r.Points
	r.Points = bestPts
	retargetEdgeItems(trial, r.ID, prev, bestPts)
	return true
}

func swimlaneBoundaryRouteEligible(in Input, trial *scene.Scene, idx int) bool {
	r := &trial.Routes[idx]
	if !r.Orthogonal || r.From == r.To || len(r.Points) < 4 {
		return false
	}
	fromLane, okF := laneOf(in, r.From)
	toLane, okT := laneOf(in, r.To)
	return (!okF || !okT || fromLane != toLane) && (okF || okT)
}

func swimlaneEndpointPlanFor(axis laneAxis, fb, tb geom.Rect, p, q geom.Point, slot int64) swimlaneEndpointPlan {
	other := axis.other()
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
	plan := swimlaneEndpointPlan{
		entry:     gridPoint{cross: pCross, rank: pRank + leaveDir*slot},
		exit:      gridPoint{cross: qCross, rank: qRank + enterDir*slot},
		startMove: moveRankUp,
		endMove:   moveRankDown,
	}
	if leaveDir < 0 {
		plan.startMove = moveRankDown
	}
	if enterDir < 0 {
		plan.endMove = moveRankUp
	}
	return plan
}

func swimlaneReservedSegments(trial *scene.Scene, idx int, axis laneAxis) []reservation {
	other := axis.other()
	r := &trial.Routes[idx]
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
	return reserved
}

func bestSwimlaneBoundaryCandidate(trial *scene.Scene, idx int, oldPts []geom.Point, baseObstacles []obstacle, reserved []reservation, plan swimlaneEndpointPlan, axis laneAxis, slot, gutter, bendWeight, crossWeight, bestCross, bestScore int64) ([]geom.Point, bool) {
	var bestPts []geom.Point
	for _, inflate := range [...]int64{gutter, 2 * gutter, 0} {
		cand, cCross, cScore, ok := swimlaneBoundarySearchCandidate(trial, idx, oldPts, baseObstacles, reserved, plan, axis, slot, inflate, bendWeight, crossWeight)
		if ok && cCross <= bestCross && cScore < bestScore {
			bestPts = cand
			bestCross, bestScore = cCross, cScore
		}
	}
	return bestPts, bestPts != nil
}

func swimlaneBoundarySearchCandidate(trial *scene.Scene, idx int, oldPts []geom.Point, baseObstacles []obstacle, reserved []reservation, plan swimlaneEndpointPlan, axis laneAxis, slot, inflate, bendWeight, crossWeight int64) ([]geom.Point, int64, int64, bool) {
	grid := newBoundarySlotGrid(baseObstacles, reserved, inflate, slot, plan.entry, plan.exit)
	grid.hard = true
	grid.crossCost = crossWeight
	search := routeSearch{
		grid:      grid,
		start:     grid.vertex(plan.entry),
		goal:      grid.vertex(plan.exit),
		startMove: plan.startMove,
		endMove:   plan.endMove,
		bend:      bendWeight,
	}
	vertices, err := search.run()
	if err != nil || len(vertices) == 0 {
		return nil, 0, 0, false
	}
	cand, ok := swimlaneGridPolyline(axis, grid, vertices, oldPts[0], oldPts[len(oldPts)-1])
	if !ok || !swimlaneCandHardClear(trial, idx, cand, grid, axis) {
		return nil, 0, 0, false
	}
	cCross := crossingsAgainstScene(trial.Routes, idx, cand)
	cBends := countOrthoBends(cand)
	cScore := cCross*crossWeight + int64(cBends)*bendWeight + manhattanLen(cand)
	return cand, cCross, cScore, true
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
	if !swimlaneGridSegmentsFree(pts, grid, axis) {
		return false
	}
	return hubBoxesClear(s, &s.Routes[idx], pts)
}

func swimlaneGridSegmentsFree(pts []geom.Point, grid *routeGrid, axis laneAxis) bool {
	other := axis.other()
	for i := 1; i < len(pts); i++ {
		a := gridPoint{cross: int64(*axis.point(&pts[i-1])), rank: int64(*other.point(&pts[i-1]))}
		b := gridPoint{cross: int64(*axis.point(&pts[i])), rank: int64(*other.point(&pts[i]))}
		if !grid.free(a, b) {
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
