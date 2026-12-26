package layout

import (
	"cmp"
	"slices"

	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

func hasReciprocalHubs(in Input, s scene.Scene) []string {
	labelled, degree, unlabelledPairs := reciprocalRouteStats(s)
	hasReciprocal := reciprocalHubMembership(s, labelled, unlabelledPairs)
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

func reciprocalRouteStats(s scene.Scene) (map[string]bool, map[string]int, map[[2]string]bool) {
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
	return labelled, degree, unlabelledPairs
}

func reciprocalHubMembership(s scene.Scene, labelled map[string]bool, unlabelledPairs map[[2]string]bool) map[string]bool {
	hasReciprocal := make(map[string]bool)
	for _, r := range s.Routes {
		if r.From != r.To && !labelled[r.ID] && unlabelledPairs[[2]string{r.To, r.From}] {
			hasReciprocal[r.From] = true
			hasReciprocal[r.To] = true
		}
	}
	return hasReciprocal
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
			case *scene.Text:
				ct := *v
				cg.Items[j] = &ct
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
	return jogEndpointsClear(s, r, pts) && hubBoxesClear(s, r, pts) && paddedLabelsClear(s, pts, gap)
}

func hubBoxesClear(s *scene.Scene, r *scene.Route, pts []geom.Point) bool {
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

type hubEdge struct {
	routeIdx    int
	peerID      string
	peerRect    geom.Rect
	peerRank    int64
	peerCenter2 int64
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
		_, hCrossHi := boxCrossSpan(hRect, rankIsX)
		hCrossLo, _ := boxCrossSpan(hRect, rankIsX)
		hCenter2 := hCrossLo + hCrossHi
		for _, dir := range [...]int64{1, -1} {
			hRank := boxRankFace(hRect, rankIsX, dir)
			eligible := collectHubEdges(in, &trial, hubID, hRank, rankIsX, dir, slot, gap, labelled, claimed)
			if len(eligible) < 2 {
				continue
			}
			slices.SortFunc(eligible, func(a, b hubEdge) int {
				return cmp.Or(cmp.Compare(a.peerCenter2, b.peerCenter2), cmp.Compare(a.routeIdx, b.routeIdx))
			})
			pCross, qCross := hubPortCrossings(eligible, hRect, rankIsX, hCenter2)
			span := hubChannelSpan(eligible, hRank, dir, slot)
			chanStep, channels := hubChannelSteps(pCross, qCross)
			if applyHubRoutes(&trial, hubID, eligible, pCross, qCross, chanStep, channels, span, hRank, dir, slot, rankIsX, gap, claimed) {
				changedAny = true
			}
		}
	}
	return trial, changedAny
}

func collectHubEdges(in Input, trial *scene.Scene, hubID string, hRank int64, rankIsX bool, dir, slot, gap int64, labelled map[string]bool, claimed []bool) []hubEdge {
	var eligible []hubEdge
	for idx := range trial.Routes {
		edge, ok := hubEdgeCandidate(in, trial, idx, hubID, hRank, rankIsX, dir, slot, gap, labelled, claimed)
		if ok {
			eligible = append(eligible, edge)
		}
	}
	return eligible
}

func hubEdgeCandidate(in Input, trial *scene.Scene, idx int, hubID string, hRank int64, rankIsX bool, dir, slot, gap int64, labelled map[string]bool, claimed []bool) (hubEdge, bool) {
	if !hubRouteEligible(in, trial, idx, labelled, claimed) {
		return hubEdge{}, false
	}
	r := &trial.Routes[idx]
	peerID, ok := hubPeerID(r, hubID)
	if !ok {
		return hubEdge{}, false
	}
	pi := hubPeerBoxIndex(trial, peerID)
	if pi < 0 {
		return hubEdge{}, false
	}
	uRect := trial.Boxes[pi].Rect
	uRank := boxRankFace(uRect, rankIsX, -dir)
	if !hubCorridorOK(trial, hubID, peerID, hRank, uRank, uRect, rankIsX, dir, slot, gap) {
		return hubEdge{}, false
	}
	uLo, uHi := boxCrossSpan(uRect, rankIsX)
	return hubEdge{routeIdx: idx, peerID: peerID, peerRect: uRect, peerRank: uRank, peerCenter2: uLo + uHi}, true
}

func hubRouteEligible(in Input, trial *scene.Scene, idx int, labelled map[string]bool, claimed []bool) bool {
	if claimed[idx] {
		return false
	}
	r := &trial.Routes[idx]
	if !r.Orthogonal || r.From == r.To || labelled[r.ID] {
		return false
	}
	return idx >= len(in.Routes) || in.Routes[idx].FromSide == geom.SideNone && in.Routes[idx].ToSide == geom.SideNone
}

func hubPeerBoxIndex(trial *scene.Scene, peerID string) int {
	pi := sceneBoxIndex(trial, peerID)
	if pi < 0 || trial.Boxes[pi].Role != scene.RoleNode || !trial.Boxes[pi].Exclusive {
		return -1
	}
	return pi
}

func hubCorridorOK(trial *scene.Scene, hubID, peerID string, hRank, uRank int64, uRect geom.Rect, rankIsX bool, dir, slot, gap int64) bool {
	if dir*(uRank-hRank) < 2*slot {
		return false
	}
	return corridorUnblocked(trial.Boxes, hubID, peerID, hRank, uRank, uRect, rankIsX, gap)
}

func hubPeerID(r *scene.Route, hubID string) (string, bool) {
	if r.From == hubID {
		return r.To, true
	}
	if r.To == hubID {
		return r.From, true
	}
	return "", false
}

func hubPortCrossings(eligible []hubEdge, hRect geom.Rect, rankIsX bool, hCenter2 int64) ([]int64, []int64) {
	hCrossLo, hCrossHi := boxCrossSpan(hRect, rankIsX)
	hCrossLen := hCrossHi - hCrossLo
	k := int64(len(eligible))
	pCross := make([]int64, len(eligible))
	for pos := range eligible {
		pCross[pos] = hCrossLo + (int64(pos+1)*hCrossLen)/(k+1)
	}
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
	return pCross, qCross
}

func hubChannelSpan(eligible []hubEdge, hRank, dir, slot int64) int64 {
	nearRank := eligible[0].peerRank
	for _, e := range eligible[1:] {
		if dir > 0 {
			nearRank = min(nearRank, e.peerRank)
		} else {
			nearRank = max(nearRank, e.peerRank)
		}
	}
	return max(0, abs64(nearRank-hRank)-2*slot)
}

func hubChannelSteps(pCross, qCross []int64) ([]int64, int64) {
	var uppers, lowers []int
	for pos := range pCross {
		if qCross[pos] < pCross[pos] {
			uppers = append(uppers, pos)
		} else if qCross[pos] > pCross[pos] {
			lowers = append(lowers, pos)
		}
	}
	channels := int64(len(uppers) + len(lowers))
	chanStep := make([]int64, len(pCross))
	step := int64(0)
	for _, pos := range uppers {
		chanStep[pos] = step
		step++
	}
	for i := len(lowers) - 1; i >= 0; i-- {
		chanStep[lowers[i]] = step
		step++
	}
	return chanStep, channels
}

func applyHubRoutes(trial *scene.Scene, hubID string, eligible []hubEdge, pCross, qCross, chanStep []int64, channels, span, hRank, dir, slot int64, rankIsX bool, gap int64, claimed []bool) bool {
	changed := false
	for pos, e := range eligible {
		raw, ok := hubRoutePoints(e, pos, pCross, qCross, chanStep, channels, span, hRank, dir, slot, rankIsX)
		if !ok {
			continue
		}
		if trial.Routes[e.routeIdx].From != hubID {
			slices.Reverse(raw)
		}
		cand := simplifyOrtho(raw)
		if !hubRouteClear(trial, e.routeIdx, cand, gap) {
			continue
		}
		prev := trial.Routes[e.routeIdx].Points
		trial.Routes[e.routeIdx].Points = cand
		retargetEdgeItems(trial, trial.Routes[e.routeIdx].ID, prev, cand)
		claimed[e.routeIdx] = true
		changed = true
	}
	return changed
}

func hubRoutePoints(e hubEdge, pos int, pCross, qCross, chanStep []int64, channels, span, hRank, dir, slot int64, rankIsX bool) ([]geom.Point, bool) {
	p0, ok0 := makeRankCrossPoint(hRank, pCross[pos], rankIsX)
	p3, ok3 := makeRankCrossPoint(e.peerRank, qCross[pos], rankIsX)
	if !ok0 || !ok3 {
		return nil, false
	}
	if pCross[pos] == qCross[pos] {
		return []geom.Point{p0, p3}, true
	}
	dist := ((chanStep[pos] + 1) * span) / (channels + 1)
	ch := hRank + dir*(slot+dist)
	p1, ok1 := makeRankCrossPoint(ch, pCross[pos], rankIsX)
	p2, ok2 := makeRankCrossPoint(ch, qCross[pos], rankIsX)
	if !ok1 || !ok2 {
		return nil, false
	}
	return []geom.Point{p0, p1, p2, p3}, true
}
