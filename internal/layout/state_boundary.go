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
	if in.Profile != scene.ProfileVector || s.Options.Thoroughness <= 1 || !hasRepeatedStateTransitionCaptions(in) {
		return
	}
	beforeM, err := scene.MeasureMetrics(&s.Dump, 0)
	if err != nil || !beforeM.HardOK || beforeM.Crossings == 0 {
		return
	}
	const (
		slot = int64(768)
		gap  = int64(256)
	)
	rankIsX := s.Options.Direction == scene.DirectionLR || s.Options.Direction == scene.DirectionRL
	var maxBoxCross int64
	hasGroup := false
	for i := range s.Boxes {
		if s.Boxes[i].Role == scene.RoleGroup {
			hasGroup = true
		}
		_, hi := boxCrossSpan(s.Boxes[i].Rect, rankIsX)
		maxBoxCross = max(maxBoxCross, hi)
	}
	if !hasGroup {
		return
	}

	type returnLane struct {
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
	var lanes []returnLane
	for idx := range s.Routes {
		r := &s.Routes[idx]
		if !r.Orthogonal || r.From == r.To || len(r.Points) < 5 {
			continue
		}
		pts := simplifyOrtho(r.Points)
		if len(pts) < 5 {
			continue
		}
		// Exterior return lane has an outer segment running along rank at cross > maxBoxCross.
		laneCross := int64(-1)
		var cs, ct int64
		for k := 1; k < len(pts); k++ {
			a, b := pts[k-1], pts[k]
			var segCross, r0, r1 int64
			isAlongRank := false
			if rankIsX && a.Y == b.Y && a.X != b.X {
				segCross, r0, r1, isAlongRank = int64(a.Y), int64(a.X), int64(b.X), true
			} else if !rankIsX && a.X == b.X && a.Y != b.Y {
				segCross, r0, r1, isAlongRank = int64(a.X), int64(a.Y), int64(b.Y), true
			}
			if isAlongRank && segCross > maxBoxCross && segCross > laneCross {
				laneCross = segCross
				cs, ct = r0, r1
			}
		}
		if laneCross <= maxBoxCross {
			continue
		}
		fi, ti := sceneBoxIndex(s, r.From), sceneBoxIndex(s, r.To)
		if fi < 0 || ti < 0 {
			continue
		}
		fLo, fHi := boxRankSpan(s.Boxes[fi].Rect, rankIsX)
		tLo, tHi := boxRankSpan(s.Boxes[ti].Rect, rankIsX)
		spanLo, spanHi := min(fLo, tLo), max(fHi, tHi)
		var srcCross int64
		if rankIsX {
			srcCross = int64(pts[0].Y)
		} else {
			srcCross = int64(pts[0].X)
		}
		var lw int64
		for i := range s.Labels {
			if s.Labels[i].Owner == r.ID {
				_, cHi := boxCrossSpan(s.Labels[i].Rect, rankIsX)
				cLo, _ := boxCrossSpan(s.Labels[i].Rect, rankIsX)
				lw = max(lw, cHi-cLo)
			}
		}
		lanes = append(lanes, returnLane{
			routeIdx:    idx,
			oldLane:     laneCross,
			sourceRank:  cs,
			targetRank:  ct,
			cs:          cs,
			ct:          ct,
			sourceCross: srcCross,
			spanLen:     spanHi - spanLo,
			labelWidth:  lw,
		})
	}
	if len(lanes) == 0 {
		return
	}

	baseLane := lanes[0].oldLane
	for _, l := range lanes[1:] {
		baseLane = min(baseLane, l.oldLane)
	}

	// Destination-ordered nested span assignment, keeping label identity keyed to route and declaration index.
	slices.SortFunc(lanes, func(a, b returnLane) int {
		return cmp.Or(
			cmp.Compare(a.spanLen, b.spanLen),
			cmp.Compare(b.sourceCross, a.sourceCross),
			cmp.Compare(a.routeIdx, b.routeIdx),
		)
	})

	trial := cloneSceneRoutesAndGroups(*s)
	trial.Labels = slices.Clone(s.Labels)

	offset := int64(0)
	for pos := range lanes {
		entry := lanes[pos]
		newLane := baseLane + offset
		offset += 2*slot + entry.labelWidth
		delta := newLane - entry.oldLane

		// Shift every label owned by this route by delta along the cross axis, preserving label ID and route owner.
		if delta != 0 {
			for li := range trial.Labels {
				if trial.Labels[li].Owner != trial.Routes[entry.routeIdx].ID {
					continue
				}
				before := trial.Labels[li].Rect
				after := before
				if rankIsX {
					nextY := int64(after.Y) + delta
					if abs64(nextY) > geom.CoordLimit || abs64(nextY+int64(after.H)) > geom.CoordLimit {
						return
					}
					after.Y = int32(nextY)
				} else {
					nextX := int64(after.X) + delta
					if abs64(nextX) > geom.CoordLimit || abs64(nextX+int64(after.W)) > geom.CoordLimit {
						return
					}
					after.X = int32(nextX)
				}
				trial.Labels[li].Rect = after
				moveCaption(&trial, labelRelocation{owner: trial.Labels[li].Owner, before: before, after: after})
			}
		}

		// Rebuild return route with newLane and destination-facing group boundary attachment when clear.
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

		ti := sceneBoxIndex(&trial, r.To)
		if ti >= 0 && trial.Boxes[ti].Role == scene.RoleGroup {
			gRect := trial.Boxes[ti].Rect
			if cand, ok := stateFacingGroupTarget(&trial, entry.routeIdx, bestPts, gRect, newLane, entry.ct, rankIsX, slot, gap); ok {
				bestPts = cand
			}
		}
		prev := r.Points
		r.Points = bestPts
		retargetEdgeItems(&trial, r.ID, prev, bestPts)
	}

	// Ensure canvas covers any shifted labels or lanes.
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
		return
	}
	trial.Canvas = geom.Size{W: int32(maxX), H: int32(maxY)}

	afterM, err := scene.MeasureMetrics(&trial.Dump, 0)
	if err == nil && afterM.HardOK && afterM.Crossings < beforeM.Crossings && afterM.SoftCost <= beforeM.SoftCost {
		*s = trial
	}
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
	_, gCrossHi := boxCrossSpan(gRect, rankIsX)
	gRankLo, gRankHi := boxRankSpan(gRect, rankIsX)

	// Prefix up to the lane segment start: [p0, p1, (cs, laneCross)]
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

	// Candidate 1: direct attachment to trailing cross boundary of target group at ct (no left-gutter wraparound).
	if gRankLo <= ct && ct <= gRankHi {
		laneEnd, ok1 := makeRankCrossPoint(ct, laneCross, rankIsX)
		targetPt, ok2 := makeRankCrossPoint(ct, gCrossHi, rankIsX)
		if ok1 && ok2 {
			cand := simplifyOrtho([]geom.Point{p0, p1, laneStart, laneEnd, targetPt})
			if stateReturnCandClear(s, idx, cand, gap) {
				return cand, true
			}
		}
	}

	// Candidate 2: approach just outside target group's leading/trailing rank boundary into a destination-side boundary port.
	gCrossLo, _ := boxCrossSpan(gRect, rankIsX)
	portCross := max(gCrossLo+slot, gCrossHi-slot)
	if portCross > gCrossHi {
		portCross = (gCrossLo + gCrossHi) / 2
	}
	for _, outsideRank := range [...]int64{gRankLo - slot, gRankLo - slot/2, gRankHi + slot/2} {
		faceRank := gRankLo
		if outsideRank > gRankHi {
			faceRank = gRankHi
		}
		p2, ok1 := makeRankCrossPoint(outsideRank, laneCross, rankIsX)
		p3, ok2 := makeRankCrossPoint(outsideRank, portCross, rankIsX)
		p4, ok3 := makeRankCrossPoint(faceRank, portCross, rankIsX)
		if !ok1 || !ok2 || !ok3 {
			continue
		}
		cand := simplifyOrtho([]geom.Point{p0, p1, laneStart, p2, p3, p4})
		if stateReturnCandClear(s, idx, cand, gap) {
			return cand, true
		}
	}
	return nil, false
}

func stateReturnCandClear(s *scene.Scene, idx int, pts []geom.Point, gap int64) bool {
	if !isOrthoPolyline(pts) || !pointsBounded(pts) {
		return false
	}
	r := &s.Routes[idx]
	fi, ti := sceneBoxIndex(s, r.From), sceneBoxIndex(s, r.To)
	if fi < 0 || ti < 0 {
		return false
	}
	if !onBoxBoundary(pts[0], s.Boxes[fi].Rect) || !onBoxBoundary(pts[len(pts)-1], s.Boxes[ti].Rect) {
		return false
	}
	for i := range s.Boxes {
		b := &s.Boxes[i]
		inScope := inRouteScope(s.Boxes, r.From, r.To, b.ID)
		if b.Exclusive && !inScope {
			if polylineHitsRectOpen(pts, b.Rect) {
				return false
			}
		} else if b.Role == scene.RoleGroup && !b.Exclusive && !inScope {
			// Avoid cutting across unrelated sibling composite state frames too.
			if polylineHitsRectOpen(pts, b.Rect) {
				return false
			}
		}
	}
	for i := range s.Labels {
		l := &s.Labels[i]
		if l.Rect.W <= 0 || l.Rect.H <= 0 {
			continue
		}
		padded, ok := inflateRect64(l.Rect, gap)
		if !ok || polylineHitsRectOpen(pts, padded) {
			return false
		}
	}
	return true
}
