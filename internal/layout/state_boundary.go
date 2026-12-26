package layout

import (
	"cmp"
	"slices"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

func hasRepeatedStateTransitionCaptions(in Input) bool {
	seen := make(map[string]int, len(in.Labels))
	for _, l := range in.Labels {
		if l.Text == "" || !routeOwner(in, l.Owner) {
			continue
		}
		seen[l.Text]++
		if seen[l.Text] >= 2 {
			return true
		}
	}
	return false
}

func refineStateGroupBoundaries(in Input, s *scene.Scene) {
	beforeM, rankIsX, ok := stateRefinementBaseline(in, s)
	if !ok {
		return
	}
	const (
		slot = int64(768)
		gap  = int64(256)
	)
	lanes, baseLane := orderedStateReturnLanes(s, rankIsX)
	if len(lanes) == 0 {
		return
	}

	trial := cloneSceneRoutesAndGroups(*s)
	trial.Labels = slices.Clone(s.Labels)
	if !applyStateReturnLanes(&trial, lanes, baseLane, rankIsX, slot, gap) {
		return
	}
	if !expandStateTrialCanvas(&trial, slot) {
		return
	}
	if stateTrialImproves(&trial, beforeM) {
		*s = trial
	}
}

func stateRefinementBaseline(in Input, s *scene.Scene) (scene.Metrics, bool, bool) {
	if in.Profile != scene.ProfileVector || s.Options.Thoroughness <= 1 || !hasRepeatedStateTransitionCaptions(in) {
		return scene.Metrics{}, false, false
	}
	beforeM, err := scene.MeasureMetrics(&s.Dump, 0)
	if err != nil || !beforeM.HardOK || beforeM.Crossings == 0 {
		return scene.Metrics{}, false, false
	}
	rankIsX := s.Options.Direction == scene.DirectionLR || s.Options.Direction == scene.DirectionRL
	return beforeM, rankIsX, true
}

func orderedStateReturnLanes(s *scene.Scene, rankIsX bool) ([]stateReturnLane, int64) {
	maxBoxCross, hasGroup := stateCrossExtent(s, rankIsX)
	if !hasGroup {
		return nil, 0
	}
	lanes := collectStateReturnLanes(s, rankIsX, maxBoxCross)
	if len(lanes) == 0 {
		return nil, 0
	}
	baseLane := lanes[0].oldLane
	for _, l := range lanes[1:] {
		baseLane = min(baseLane, l.oldLane)
	}
	slices.SortFunc(lanes, func(a, b stateReturnLane) int {
		return cmp.Or(
			cmp.Compare(a.spanLen, b.spanLen),
			cmp.Compare(b.sourceCross, a.sourceCross),
			cmp.Compare(a.routeIdx, b.routeIdx),
		)
	})
	return lanes, baseLane
}

func stateTrialImproves(trial *scene.Scene, beforeM scene.Metrics) bool {
	afterM, err := scene.MeasureMetrics(&trial.Dump, 0)
	return err == nil && afterM.HardOK && afterM.Crossings < beforeM.Crossings && afterM.SoftCost <= beforeM.SoftCost && stateRoutesClearOfCaptions(trial)
}

type stateReturnLane struct {
	routeIdx    int
	oldLane     int64
	sourceRank  int64
	targetRank  int64
	cs          int64
	ct          int64
	sourceCross int64
	spanLen     int64
	labelWidth  int64
}

func stateCrossExtent(s *scene.Scene, rankIsX bool) (int64, bool) {
	var maxBoxCross int64
	hasGroup := false
	for i := range s.Boxes {
		if s.Boxes[i].Role == scene.RoleGroup {
			hasGroup = true
		}
		_, hi := boxCrossSpan(s.Boxes[i].Rect, rankIsX)
		maxBoxCross = max(maxBoxCross, hi)
	}
	return maxBoxCross, hasGroup
}

func collectStateReturnLanes(s *scene.Scene, rankIsX bool, maxBoxCross int64) []stateReturnLane {
	var lanes []stateReturnLane
	for idx := range s.Routes {
		if lane, ok := stateReturnLaneForRoute(s, idx, rankIsX, maxBoxCross); ok {
			lanes = append(lanes, lane)
		}
	}
	return lanes
}

func stateReturnLaneForRoute(s *scene.Scene, idx int, rankIsX bool, maxBoxCross int64) (stateReturnLane, bool) {
	r := &s.Routes[idx]
	if !r.Orthogonal || r.From == r.To || len(r.Points) < 5 {
		return stateReturnLane{}, false
	}
	pts := simplifyOrtho(r.Points)
	if len(pts) < 5 {
		return stateReturnLane{}, false
	}
	laneCross, cs, ct, ok := stateOuterLane(pts, rankIsX, maxBoxCross)
	if !ok {
		return stateReturnLane{}, false
	}
	fi, ti := sceneBoxIndex(s, r.From), sceneBoxIndex(s, r.To)
	if fi < 0 || ti < 0 {
		return stateReturnLane{}, false
	}
	fLo, fHi := boxRankSpan(s.Boxes[fi].Rect, rankIsX)
	tLo, tHi := boxRankSpan(s.Boxes[ti].Rect, rankIsX)
	spanLo, spanHi := min(fLo, tLo), max(fHi, tHi)
	return stateReturnLane{
		routeIdx:    idx,
		oldLane:     laneCross,
		sourceRank:  cs,
		targetRank:  ct,
		cs:          cs,
		ct:          ct,
		sourceCross: stateSourceCross(pts[0], rankIsX),
		spanLen:     spanHi - spanLo,
		labelWidth:  stateLabelCrossWidth(s, r.ID, rankIsX),
	}, true
}

func stateOuterLane(pts []geom.Point, rankIsX bool, maxBoxCross int64) (int64, int64, int64, bool) {
	laneCross := int64(-1)
	var cs, ct int64
	for k := 1; k < len(pts); k++ {
		segCross, r0, r1, along := stateRankSegment(pts[k-1], pts[k], rankIsX)
		if along && segCross > maxBoxCross && segCross > laneCross {
			laneCross = segCross
			cs, ct = r0, r1
		}
	}
	return laneCross, cs, ct, laneCross > maxBoxCross
}

func stateRankSegment(a, b geom.Point, rankIsX bool) (int64, int64, int64, bool) {
	if rankIsX && a.Y == b.Y && a.X != b.X {
		return int64(a.Y), int64(a.X), int64(b.X), true
	}
	if !rankIsX && a.X == b.X && a.Y != b.Y {
		return int64(a.X), int64(a.Y), int64(b.Y), true
	}
	return 0, 0, 0, false
}

func stateSourceCross(p geom.Point, rankIsX bool) int64 {
	if rankIsX {
		return int64(p.Y)
	}
	return int64(p.X)
}

func stateLabelCrossWidth(s *scene.Scene, owner string, rankIsX bool) int64 {
	var width int64
	for i := range s.Labels {
		if s.Labels[i].Owner != owner {
			continue
		}
		cLo, cHi := boxCrossSpan(s.Labels[i].Rect, rankIsX)
		width = max(width, cHi-cLo)
	}
	return width
}

func applyStateReturnLanes(trial *scene.Scene, lanes []stateReturnLane, baseLane int64, rankIsX bool, slot, gap int64) bool {
	offset := int64(0)
	for pos := range lanes {
		entry := lanes[pos]
		newLane := baseLane + offset
		offset += 2*slot + entry.labelWidth
		if !shiftStateRouteLabels(trial, entry, newLane-entry.oldLane, rankIsX) {
			return false
		}
		rebuildStateReturnRoute(trial, entry, newLane, rankIsX, slot, gap)
	}
	return true
}

func shiftStateRouteLabels(trial *scene.Scene, entry stateReturnLane, delta int64, rankIsX bool) bool {
	if delta == 0 {
		return true
	}
	owner := trial.Routes[entry.routeIdx].ID
	for li := range trial.Labels {
		if trial.Labels[li].Owner != owner {
			continue
		}
		before := trial.Labels[li].Rect
		after, ok := shiftedStateLabelRect(before, delta, rankIsX)
		if !ok {
			return false
		}
		trial.Labels[li].Rect = after
		moveCaption(trial, labelRelocation{owner: owner, before: before, after: after})
	}
	return true
}

func shiftedStateLabelRect(before geom.Rect, delta int64, rankIsX bool) (geom.Rect, bool) {
	after := before
	if rankIsX {
		nextY := int64(after.Y) + delta
		if abs64(nextY) > geom.CoordLimit || abs64(nextY+int64(after.H)) > geom.CoordLimit {
			return geom.Rect{}, false
		}
		after.Y = int32(nextY)
		return after, true
	}
	nextX := int64(after.X) + delta
	if abs64(nextX) > geom.CoordLimit || abs64(nextX+int64(after.W)) > geom.CoordLimit {
		return geom.Rect{}, false
	}
	after.X = int32(nextX)
	return after, true
}

func rebuildStateReturnRoute(trial *scene.Scene, entry stateReturnLane, newLane int64, rankIsX bool, slot, gap int64) {
	r := &trial.Routes[entry.routeIdx]
	pts := simplifyOrtho(r.Points)
	shifted := make([]geom.Point, len(pts))
	for i, p := range pts {
		if rankIsX && int64(p.Y) == entry.oldLane {
			p.Y = int32(newLane)
		} else if !rankIsX && int64(p.X) == entry.oldLane {
			p.X = int32(newLane)
		}
		shifted[i] = p
	}
	bestPts := simplifyOrtho(shifted)
	ti := sceneBoxIndex(trial, r.To)
	if ti >= 0 && trial.Boxes[ti].Role == scene.RoleGroup {
		if cand, ok := stateFacingGroupTarget(trial, entry.routeIdx, bestPts, trial.Boxes[ti].Rect, newLane, entry.ct, rankIsX, slot, gap); ok {
			bestPts = cand
		}
	}
	prev := r.Points
	r.Points = bestPts
	retargetEdgeItems(trial, r.ID, prev, bestPts)
}

func expandStateTrialCanvas(trial *scene.Scene, slot int64) bool {
	maxX, maxY := int64(trial.Canvas.W), int64(trial.Canvas.H)
	for _, l := range trial.Labels {
		maxX = max(maxX, int64(l.Rect.X)+int64(l.Rect.W)+slot)
		maxY = max(maxY, int64(l.Rect.Y)+int64(l.Rect.H)+slot)
	}
	for _, r := range trial.Routes {
		for _, p := range r.Points {
			maxX = max(maxX, int64(p.X)+slot)
			maxY = max(maxY, int64(p.Y)+slot)
		}
	}
	if maxX > geom.CoordLimit || maxY > geom.CoordLimit {
		return false
	}
	trial.Canvas = geom.Size{W: int32(maxX), H: int32(maxY)}
	return true
}

func stateRoutesClearOfCaptions(s *scene.Scene) bool {
	for i := range s.Labels {
		label := &s.Labels[i]
		if label.Rect.W <= 0 || label.Rect.H <= 0 {
			continue
		}
		for j := range s.Routes {
			if polylineHitsRectOpen(s.Routes[j].Points, label.Rect) {
				return false
			}
		}
	}
	return true
}

func stateFacingGroupTarget(
	s *scene.Scene,
	idx int,
	shifted []geom.Point,
	gRect geom.Rect,
	laneCross, ct int64,
	rankIsX bool,
	slot, gap int64,
) ([]geom.Point, bool) {
	if len(shifted) < 4 {
		return nil, false
	}
	p0, p1 := shifted[0], shifted[1]
	var cs int64
	if rankIsX {
		cs = int64(p1.X)
	} else {
		cs = int64(p1.Y)
	}
	laneStart, okS := makeRankCrossPoint(cs, laneCross, rankIsX)
	if !okS {
		return nil, false
	}
	if cand, ok := stateDirectGroupTarget(s, idx, p0, p1, laneStart, gRect, laneCross, ct, rankIsX, gap); ok {
		return cand, true
	}
	return stateBoundaryPortTarget(s, idx, p0, p1, laneStart, gRect, laneCross, rankIsX, slot, gap)
}

func stateDirectGroupTarget(s *scene.Scene, idx int, p0, p1, laneStart geom.Point, gRect geom.Rect, laneCross, ct int64, rankIsX bool, gap int64) ([]geom.Point, bool) {
	gRankLo, gRankHi := boxRankSpan(gRect, rankIsX)
	if ct < gRankLo || gRankHi < ct {
		return nil, false
	}
	_, gCrossHi := boxCrossSpan(gRect, rankIsX)
	laneEnd, ok1 := makeRankCrossPoint(ct, laneCross, rankIsX)
	targetPt, ok2 := makeRankCrossPoint(ct, gCrossHi, rankIsX)
	if !ok1 || !ok2 {
		return nil, false
	}
	cand := simplifyOrtho([]geom.Point{p0, p1, laneStart, laneEnd, targetPt})
	if stateReturnCandClear(s, idx, cand, gap) {
		return cand, true
	}
	return nil, false
}

func stateBoundaryPortTarget(s *scene.Scene, idx int, p0, p1, laneStart geom.Point, gRect geom.Rect, laneCross int64, rankIsX bool, slot, gap int64) ([]geom.Point, bool) {
	gRankLo, gRankHi := boxRankSpan(gRect, rankIsX)
	gCrossLo, gCrossHi := boxCrossSpan(gRect, rankIsX)
	portCross := max(gCrossLo+slot, gCrossHi-slot)
	if portCross > gCrossHi {
		portCross = (gCrossLo + gCrossHi) / 2
	}
	for _, outsideRank := range [...]int64{gRankLo - slot, gRankLo - slot/2, gRankHi + slot/2} {
		if cand, ok := stateOutsidePortCandidate(s, idx, p0, p1, laneStart, outsideRank, portCross, gRankLo, gRankHi, laneCross, rankIsX, gap); ok {
			return cand, true
		}
	}
	return nil, false
}

func stateOutsidePortCandidate(s *scene.Scene, idx int, p0, p1, laneStart geom.Point, outsideRank, portCross, gRankLo, gRankHi, laneCross int64, rankIsX bool, gap int64) ([]geom.Point, bool) {
	faceRank := gRankLo
	if outsideRank > gRankHi {
		faceRank = gRankHi
	}
	p2, ok1 := makeRankCrossPoint(outsideRank, laneCross, rankIsX)
	p3, ok2 := makeRankCrossPoint(outsideRank, portCross, rankIsX)
	p4, ok3 := makeRankCrossPoint(faceRank, portCross, rankIsX)
	if !ok1 || !ok2 || !ok3 {
		return nil, false
	}
	cand := simplifyOrtho([]geom.Point{p0, p1, laneStart, p2, p3, p4})
	if stateReturnCandClear(s, idx, cand, gap) {
		return cand, true
	}
	return nil, false
}

func stateReturnCandClear(s *scene.Scene, idx int, pts []geom.Point, gap int64) bool {
	if !isOrthoPolyline(pts) || !pointsBounded(pts) {
		return false
	}
	r := &s.Routes[idx]
	if !stateEndpointsOnBoxes(s, r, pts) {
		return false
	}
	return stateBoxesClear(s, r, pts) && paddedLabelsClear(s, pts, gap)
}

func stateEndpointsOnBoxes(s *scene.Scene, r *scene.Route, pts []geom.Point) bool {
	fi, ti := sceneBoxIndex(s, r.From), sceneBoxIndex(s, r.To)
	if fi < 0 || ti < 0 {
		return false
	}
	return onBoxBoundary(pts[0], s.Boxes[fi].Rect) && onBoxBoundary(pts[len(pts)-1], s.Boxes[ti].Rect)
}

func stateBoxesClear(s *scene.Scene, r *scene.Route, pts []geom.Point) bool {
	for i := range s.Boxes {
		if !stateBoxClear(s, r, &s.Boxes[i], pts) {
			return false
		}
	}
	return true
}

func stateBoxClear(s *scene.Scene, r *scene.Route, b *scene.Box, pts []geom.Point) bool {
	inScope := inRouteScope(s.Boxes, r.From, r.To, b.ID)
	if b.Exclusive && !inScope {
		return !polylineHitsRectOpen(pts, b.Rect)
	}
	if b.Role == scene.RoleGroup && !b.Exclusive && !inScope {
		return !polylineHitsRectOpen(pts, b.Rect)
	}
	return true
}
