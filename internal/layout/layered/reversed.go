package layered

import "github.com/gosuda/elegant-mermaid/internal/geom"

type ReversedRun struct {
	Edge                                               int32
	Lane, SourceX, TargetX, TargetRunX                 int32
	SourceGap, TargetGap, SourceSegment, TargetSegment int32
}

func drawChain(p *Proper, e ProperEdge) bool {
	if e.Original < 0 {
		return false
	}
	if len(p.Original) == 0 {
		return true
	}
	original := p.Original[e.Original]
	return !original.Synthetic && !original.Reversed
}

func reversedRuns(p *Proper, x []int32, r *Routing) error {
	right, maxLabel := reversedLaneBounds(p, x)
	lanes := laneSequence{right: right, maxLabel: maxLabel}
	for i, e := range p.Original {
		if !e.Reversed || e.Synthetic || e.SelfLoop() {
			continue
		}
		lane, err := lanes.next(p, i)
		if err != nil {
			return err
		}
		run, err := newReversedRun(p, r, int32(i), lane)
		if err != nil {
			return err
		}
		r.Reversed = append(r.Reversed, run)
	}
	return nil
}

func reversedLaneBounds(p *Proper, x []int32) (int64, int64) {
	var right, maxLabel int64
	for i, n := range p.Nodes {
		right = max(right, int64(x[i])-int64(n.W)/2+int64(n.W)+int64(n.Extent))
	}
	for _, e := range p.Original {
		if e.Reversed && e.Label != nil {
			maxLabel = max(maxLabel, int64(e.Label.W))
		}
	}
	return right, maxLabel
}

func newReversedRun(p *Proper, r *Routing, i, lane int32) (ReversedRun, error) {
	first, last, err := routeChainEnds(p, i)
	if err != nil {
		return ReversedRun{}, err
	}
	e := p.Original[i]
	run := ReversedRun{Edge: i, Lane: lane, SourceX: r.TargetX[last], TargetX: r.SourceX[first], TargetRunX: r.sourceRun(int(first)), SourceGap: p.Rank[e.Tail] - 1, TargetGap: p.Rank[e.Head]}
	run.SourceSegment = appendReversedSegment(&r.Gaps[run.SourceGap], run.SourceX, lane, e.Decl, 0)
	run.TargetSegment = appendReversedSegment(&r.Gaps[run.TargetGap], gutterRun(p, r, e.Head, first), lane, e.Decl, 1)
	return run, nil
}

func appendReversedSegment(gap *RoutingGap, x, lane, decl, order int32) int32 {
	index := int32(len(gap.Segments))
	gap.Segments = append(gap.Segments, RoutingSegment{Tail: -1, Head: -1, Decl: decl, Slot: -1, SourceX: x, TargetX: lane, Order: order})
	return index
}

func (g routeGeometry) slotLine(gap, index int32) (int32, error) {
	slot := g.r.Gaps[gap].Segments[index].Slot
	return coordinate(int64(g.top[gap]) + int64(g.heights[gap]) + int64(g.slot)*(int64(slot)+1) + int64(g.slot)/2)
}

func (g routeGeometry) reversedPoints(routes []EdgeRoute, labels *labelPlacement) error {
	p, y, r := g.p, g.y, g.r
	lines := make([]laneLines, len(r.Reversed))
	for k, run := range r.Reversed {
		cs, err := g.slotLine(run.SourceGap, run.SourceSegment)
		if err != nil {
			return err
		}
		ct, err := g.slotLine(run.TargetGap, run.TargetSegment)
		if err != nil {
			return err
		}
		lines[k] = laneLines{source: cs, target: ct}
	}
	for k, run := range r.Reversed {
		cs, ct := lines[k].source, lines[k].target
		e := p.Original[run.Edge]
		bottom, err := coordinate(int64(y[e.Head]) + int64(semanticHeight(p, e.Head)))
		if err != nil {
			return err
		}
		routes[run.Edge].Points = appendRoutePoints(nil, []geom.Point{{X: run.SourceX, Y: y[e.Tail]}, {X: run.SourceX, Y: cs}, {X: run.Lane, Y: cs}, {X: run.Lane, Y: ct}, {X: run.TargetRunX, Y: ct}, {X: run.TargetRunX, Y: bottom}, {X: run.TargetX, Y: bottom}})
		if err := reversedLabel(p, r.Reversed, lines, k, labels); err != nil {
			return err
		}
	}
	return nil
}

type laneLines struct{ source, target int32 }

func laneCrossings(runs []ReversedRun, lines []laneLines, left, right int64) []int64 {
	var ys []int64
	for k, run := range runs {
		for _, h := range [...][2]int32{{run.SourceX, lines[k].source}, {run.TargetX, lines[k].target}} {
			if int64(min(h[0], run.Lane)) < right && int64(max(h[0], run.Lane)) >= left {
				ys = append(ys, int64(h[1]))
			}
		}
	}
	return ys
}

func labelClear(top, height, clearance int64, lines []int64) bool {
	for _, line := range lines {
		if top-clearance <= line && line < top+height+clearance {
			return false
		}
	}
	return true
}

func clearLabelTop(center, height, clearance int64, lines []int64) int64 {
	if labelClear(center, height, clearance, lines) {
		return center
	}
	best, found := center, false
	for _, line := range lines {
		for _, top := range [...]int64{line + clearance + 1, line - height - clearance} {
			distance, bestDistance := max(top-center, center-top), max(best-center, center-best)
			if labelClear(top, height, clearance, lines) && (!found || distance < bestDistance || distance == bestDistance && top < best) {
				best, found = top, true
			}
		}
	}
	return best
}

func reversedLabel(p *Proper, runs []ReversedRun, lines []laneLines, k int, labels *labelPlacement) error {
	run := runs[k]
	label := p.Original[run.Edge].Label
	if label == nil {
		return nil
	}
	x := int64(run.Lane) + int64(p.Slot)
	center := (int64(lines[k].source)+int64(lines[k].target))/2 - int64(label.H)/2
	top := clearLabelTop(center, int64(label.H), int64(p.Slot)/2, laneCrossings(runs, lines, x, x+int64(label.W)))
	rect, err := rectangle(x, top, int64(label.W), int64(label.H))
	if err != nil {
		return err
	}
	return labels.stack(label, rect, rect, p.Slot)
}
