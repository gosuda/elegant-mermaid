package layout

import (
	"slices"

	"github.com/gosuda/elegant-mermaid/internal/layout/layered"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

func layoutFlowchartFamily(in Input, base scene.Scene, budget bool) (scene.Scene, bool) {
	if in.Profile != scene.ProfileVector || base.Options.Thoroughness <= 1 {
		return base, budget
	}
	best := base
	before, err := scene.MeasureMetrics(&best.Dump, 0)
	if err != nil || !before.HardOK || before.Crossings == 0 {
		return best, budget
	}
	best, before, budget = flowchartFeedbackBest(in, base, best, before, budget)
	return flowchartHubBest(in, best, before), budget
}

func flowchartFeedbackBest(in Input, base, best scene.Scene, before scene.Metrics, budget bool) (scene.Scene, scene.Metrics, bool) {
	flipped := feedbackIDs(in)
	if len(flipped) == 0 {
		return best, before, budget
	}
	trial, capped, _, err := layoutLayered(reverseFeedback(in, flipped))
	if err != nil {
		return best, before, budget
	}
	budget = budget || capped
	restoreFeedback(&trial, base.Routes, flipped)
	if !fewerCrossings(&trial.Dump, before.Crossings, before.SoftCost) {
		return best, before, budget
	}
	after, _ := scene.MeasureMetrics(&trial.Dump, 0)
	return trial, after, budget
}

func flowchartHubBest(in Input, best scene.Scene, before scene.Metrics) scene.Scene {
	if !before.HardOK || before.Crossings == 0 {
		return best
	}
	hubTrial, ok := trialReciprocalHubPorts(in, best)
	if ok && fewerCrossings(&hubTrial.Dump, before.Crossings, before.SoftCost) {
		return hubTrial
	}
	return best
}

func fewerCrossings(dump *scene.Dump, crossings, cost int64) bool {
	after, err := scene.MeasureMetrics(dump, 0)
	return err == nil && after.HardOK && after.Crossings < crossings && after.SoftCost <= cost
}

func feedbackGraph(in Input) layered.Graph {
	index := make(map[string]int32, len(in.Boxes))
	var graph layered.Graph
	for _, box := range in.Boxes {
		if box.Role != scene.RoleNode {
			continue
		}
		decl := int32(len(graph.Nodes))
		index[box.ID] = decl
		graph.Nodes = append(graph.Nodes, layered.Node{ID: box.ID, Decl: decl})
	}
	for i, r := range in.Routes {
		from, fromNode := index[r.From]
		to, toNode := index[r.To]
		if fromNode && toNode && from != to {
			graph.Edges = append(graph.Edges, layered.Edge{Tail: from, Head: to, MinLen: 1, Decl: int32(i)})
		}
	}
	return graph
}

func feedbackIDs(in Input) map[string]bool {
	graph := feedbackGraph(in)
	reversed, err := layered.BreakCycles(&graph)
	if err != nil || !slices.Contains(reversed, true) {
		return nil
	}
	labelled := make(map[string]bool, len(in.Labels))
	for _, l := range in.Labels {
		labelled[l.Owner] = true
	}
	unlabelled := make(map[[2]string]bool, len(in.Routes))
	for _, r := range in.Routes {
		if !labelled[r.ID] {
			unlabelled[[2]string{r.From, r.To}] = true
		}
	}
	flipped := make(map[string]bool)
	for i, back := range reversed {
		r := in.Routes[graph.Edges[i].Decl]
		if back && (labelled[r.ID] || !unlabelled[[2]string{r.To, r.From}]) {
			flipped[r.ID] = true
		}
	}
	return flipped
}

func reverseFeedback(in Input, flipped map[string]bool) Input {
	in.Routes = slices.Clone(in.Routes)
	for i := range in.Routes {
		r := &in.Routes[i]
		if !flipped[r.ID] {
			continue
		}
		r.From, r.To = r.To, r.From
		r.MarkerStart, r.MarkerEnd = r.MarkerEnd, r.MarkerStart
		r.FromSide, r.ToSide = r.ToSide, r.FromSide
	}
	return in
}

func restoreFeedback(s *scene.Scene, authored []scene.Route, flipped map[string]bool) {
	for i := range s.Routes {
		r := &s.Routes[i]
		if !flipped[r.ID] {
			continue
		}
		points := r.Points
		slices.Reverse(points)
		*r = authored[i]
		r.Points = points
	}
	for _, group := range s.Groups {
		if group.Role == scene.GroupRoleEdge && flipped[group.Owner] {
			restoreMarkerOrder(group.Items)
		}
	}
}

func restoreMarkerOrder(items []scene.Primitive) {
	first := -1
	for i, item := range items {
		if _, ok := item.(*scene.MarkerRef); !ok {
			continue
		}
		if first >= 0 {
			items[first], items[i] = items[i], items[first]
			return
		}
		first = i
	}
}
