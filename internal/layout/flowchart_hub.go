package layout

import (
	"cmp"
	"slices"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

func hasReciprocalHubs(in Input, s scene.Scene) []string {
	labelled := make(map[string]bool, len(s.Labels))
	for _, l := range s.Labels {
		labelled[l.Owner] = true
	}
	degree := make(map[string]int, len(s.Boxes))
	unlabelledPairs := make(map[[2]string]bool, len(s.Routes))
	for _, r := range s.Routes {
		if r.From == r.To {
			continue
		}
		degree[r.From]++
		degree[r.To]++
		if !labelled[r.ID] {
			unlabelledPairs[[2]string{r.From, r.To}] = true
		}
	}
	hasReciprocal := make(map[string]bool)
	for _, r := range s.Routes {
		if r.From != r.To && !labelled[r.ID] && unlabelledPairs[[2]string{r.To, r.From}] {
			hasReciprocal[r.From] = true
			hasReciprocal[r.To] = true
		}
	}
	var hubs []string
	for _, b := range in.Boxes {
		if b.Role == scene.RoleNode && b.Exclusive && degree[b.ID] >= 4 && hasReciprocal[b.ID] {
			hubs = append(hubs, b.ID)
		}
	}
	slices.SortStableFunc(hubs, func(a, b string) int {
		return cmp.Compare(degree[b], degree[a])
	})
	return hubs
}

func boxRankSpan(r geom.Rect, rankIsX bool) (int64, int64) {
	if rankIsX {
		return int64(r.X), int64(r.X) + int64(r.W)
	}
	return int64(r.Y), int64(r.Y) + int64(r.H)
}

func boxCrossSpan(r geom.Rect, rankIsX bool) (int64, int64) {
	if rankIsX {
		return int64(r.Y), int64(r.Y) + int64(r.H)
	}
	return int64(r.X), int64(r.X) + int64(r.W)
}

func boxRankFace(r geom.Rect, rankIsX bool, dir int64) int64 {
	lo, hi := boxRankSpan(r, rankIsX)
	if dir > 0 {
		return hi
	}
	return lo
}

func makeRankCrossPoint(rankCoord, crossCoord int64, rankIsX bool) (geom.Point, bool) {
	if abs64(rankCoord) > geom.CoordLimit || abs64(crossCoord) > geom.CoordLimit {
		return geom.Point{}, false
	}
	if rankIsX {
		return geom.Point{X: int32(rankCoord), Y: int32(crossCoord)}, true
	}
	return geom.Point{X: int32(crossCoord), Y: int32(rankCoord)}, true
}

func cloneSceneRoutesAndGroups(base scene.Scene) scene.Scene {
	out := base
	out.Routes = make([]scene.Route, len(base.Routes))
	for i, r := range base.Routes {
		r.Points = slices.Clone(r.Points)
		out.Routes[i] = r
	}
	out.Groups = make([]*scene.Group, len(base.Groups))
	for i, g := range base.Groups {
		cg := *g
		cg.Items = make([]scene.Primitive, len(g.Items))
		for j, it := range g.Items {
			switch v := it.(type) {
			case *scene.Polyline:
				cp := *v
				cp.Points = slices.Clone(v.Points)
				cg.Items[j] = &cp
			case *scene.MarkerRef:
				cm := *v
				cg.Items[j] = &cm
			default:
				cg.Items[j] = it
			}
		}
		out.Groups[i] = &cg
	}
	return out
}

func corridorUnblocked(boxes []scene.Box, hubID, peerID string, hRank, uRank int64, uRect geom.Rect, rankIsX bool, gap int64) bool {
	rLo, rHi := min(hRank, uRank), max(hRank, uRank)
	uCrossLo, uCrossHi := boxCrossSpan(uRect, rankIsX)
	for i := range boxes {
		b := &boxes[i]
		if !b.Exclusive || b.ID == hubID || b.ID == peerID {
			continue
		}
		bRLo, bRHi := boxRankSpan(b.Rect, rankIsX)
		if bRHi <= rLo || bRLo >= rHi {
			continue
		}
		bCLo, bCHi := boxCrossSpan(b.Rect, rankIsX)
		if bCLo-gap < uCrossHi && uCrossLo < bCHi+gap {
			return false
		}
	}
	return true
}

func hubRouteClear(s *scene.Scene, idx int, pts []geom.Point, gap int64) bool {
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
	if (s.Boxes[fi].Exclusive && polylineHitsRectOpen(pts, s.Boxes[fi].Rect)) ||
		(s.Boxes[ti].Exclusive && polylineHitsRectOpen(pts, s.Boxes[ti].Rect)) {
		return false
	}
	for i := range s.Boxes {
		b := &s.Boxes[i]
		if !b.Exclusive || b.ID == r.From || b.ID == r.To || inRouteScope(s.Boxes, r.From, r.To, b.ID) {
			continue
		}
		if polylineHitsRectOpen(pts, b.Rect) {
			return false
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

func trialReciprocalHubPorts(in Input, base scene.Scene) (scene.Scene, bool) {
	hubs := hasReciprocalHubs(in, base)
	if len(hubs) == 0 {
		return base, false
	}
	const (
		slot = int64(768)
		gap  = int64(256)
	)
	rankIsX := base.Options.Direction == scene.DirectionLR || base.Options.Direction == scene.DirectionRL
	labelled := make(map[string]bool, len(base.Labels))
	for _, l := range base.Labels {
		labelled[l.Owner] = true
	}
	trial := cloneSceneRoutesAndGroups(base)
	claimed := make([]bool, len(trial.Routes))
	changedAny := false

	for _, hubID := range hubs {
		hi := sceneBoxIndex(&trial, hubID)
		if hi < 0 {
			continue
		}
		hRect := trial.Boxes[hi].Rect
		hCrossLo, hCrossHi := boxCrossSpan(hRect, rankIsX)
		hCrossLen := hCrossHi - hCrossLo
		hCenter2 := hCrossLo + hCrossHi

		for _, dir := range [...]int64{1, -1} {
			hRank := boxRankFace(hRect, rankIsX, dir)
			type hubEdge struct {
				routeIdx    int
				peerID      string
				peerRect    geom.Rect
				peerRank    int64
				peerCenter2 int64
			}
			var eligible []hubEdge
			for idx := range trial.Routes {
				if claimed[idx] {
					continue
				}
				r := &trial.Routes[idx]
				if !r.Orthogonal || r.From == r.To || labelled[r.ID] {
					continue
				}
				if idx < len(in.Routes) && (in.Routes[idx].FromSide != geom.SideNone || in.Routes[idx].ToSide != geom.SideNone) {
					continue
				}
				var peerID string
				if r.From == hubID {
					peerID = r.To
				} else if r.To == hubID {
					peerID = r.From
				} else {
					continue
				}
				pi := sceneBoxIndex(&trial, peerID)
				if pi < 0 || trial.Boxes[pi].Role != scene.RoleNode || !trial.Boxes[pi].Exclusive {
					continue
				}
				uRect := trial.Boxes[pi].Rect
				uRank := boxRankFace(uRect, rankIsX, -dir)
				if dir*(uRank-hRank) < 2*slot {
					continue
				}
				if !corridorUnblocked(trial.Boxes, hubID, peerID, hRank, uRank, uRect, rankIsX, gap) {
					continue
				}
				uLo, uHi := boxCrossSpan(uRect, rankIsX)
				eligible = append(eligible, hubEdge{
					routeIdx:    idx,
					peerID:      peerID,
					peerRect:    uRect,
					peerRank:    uRank,
					peerCenter2: uLo + uHi,
				})
			}
			if len(eligible) < 2 {
				continue
			}
			// Order both sides together by opposite endpoint position, with original edge index as final tie-break.
			slices.SortFunc(eligible, func(a, b hubEdge) int {
				return cmp.Or(cmp.Compare(a.peerCenter2, b.peerCenter2), cmp.Compare(a.routeIdx, b.routeIdx))
			})
			k := int64(len(eligible))
			pCross := make([]int64, len(eligible))
			for pos := range eligible {
				pCross[pos] = hCrossLo + (int64(pos+1)*hCrossLen)/(k+1)
			}

			// Group by peer node to assign opposite-side ports ordered by (hub center, original edge index).
			byPeer := make(map[string][]int)
			for pos, e := range eligible {
				byPeer[e.peerID] = append(byPeer[e.peerID], pos)
			}
			qCross := make([]int64, len(eligible))
			for _, positions := range byPeer {
				slices.SortFunc(positions, func(a, b int) int {
					return cmp.Or(cmp.Compare(hCenter2, hCenter2), cmp.Compare(eligible[a].routeIdx, eligible[b].routeIdx))
				})
				uRect := eligible[positions[0]].peerRect
				uLo, uHi := boxCrossSpan(uRect, rankIsX)
				uLen := uHi - uLo
				ku := int64(len(positions))
				for j, pos := range positions {
					qCross[pos] = uLo + (int64(j+1)*uLen)/(ku+1)
				}
			}

			nearRank := eligible[0].peerRank
			for _, e := range eligible[1:] {
				if dir > 0 {
					nearRank = min(nearRank, e.peerRank)
				} else {
					nearRank = max(nearRank, e.peerRank)
				}
			}
			span := abs64(nearRank-hRank) - 2*slot
			if span < 0 {
				span = 0
			}

			var uppers, lowers []int
			for pos := range eligible {
				if qCross[pos] < pCross[pos] {
					uppers = append(uppers, pos)
				} else if qCross[pos] > pCross[pos] {
					lowers = append(lowers, pos)
				}
			}
			m := int64(len(uppers) + len(lowers))
			chanStep := make([]int64, len(eligible))
			step := int64(0)
			for _, pos := range uppers {
				chanStep[pos] = step
				step++
			}
			for i := len(lowers) - 1; i >= 0; i-- {
				chanStep[lowers[i]] = step
				step++
			}

			for pos, e := range eligible {
				p0, ok0 := makeRankCrossPoint(hRank, pCross[pos], rankIsX)
				p3, ok3 := makeRankCrossPoint(e.peerRank, qCross[pos], rankIsX)
				if !ok0 || !ok3 {
					continue
				}
				var raw []geom.Point
				if pCross[pos] == qCross[pos] {
					raw = []geom.Point{p0, p3}
				} else {
					dist := ((chanStep[pos] + 1) * span) / (m + 1)
					ch := hRank + dir*(slot+dist)
					p1, ok1 := makeRankCrossPoint(ch, pCross[pos], rankIsX)
					p2, ok2 := makeRankCrossPoint(ch, qCross[pos], rankIsX)
					if !ok1 || !ok2 {
						continue
					}
					raw = []geom.Point{p0, p1, p2, p3}
				}
				if trial.Routes[e.routeIdx].From != hubID {
					slices.Reverse(raw)
				}
				cand := simplifyOrtho(raw)
				if hubRouteClear(&trial, e.routeIdx, cand, gap) {
					prev := trial.Routes[e.routeIdx].Points
					trial.Routes[e.routeIdx].Points = cand
					retargetEdgeItems(&trial, trial.Routes[e.routeIdx].ID, prev, cand)
					claimed[e.routeIdx] = true
					changedAny = true
				}
			}
		}
	}
	return trial, changedAny
}
