package layered

func reachOutsideGutter(p *Proper, layers [][]int32, x []int32) error {
	if p.LabelGutter <= 1 || p.PortGap <= 0 {
		return nil
	}
	right, ok := junctionRightEdge(p, x)
	if !ok {
		return nil
	}
	for _, layer := range layers {
		if len(layer) != 1 {
			continue
		}
		v := layer[0]
		if dx := junctionOffset(p, x, v, right); dx > 0 {
			next, err := coordinate(int64(x[v]) + dx)
			if err != nil {
				return err
			}
			x[v] = next
		}
	}
	return nil
}

func junctionRightEdge(p *Proper, x []int32) (int64, bool) {
	var right int64
	for i := range p.Nodes {
		n := &p.Nodes[i]
		if n.Border != BorderNone || n.Extent != 0 {
			return 0, false
		}
		if !n.Dummy {
			right = max(right, int64(x[i])+int64(n.W-n.W/2))
		}
	}
	return right, true
}

func junctionOffset(p *Proper, x []int32, v int32, right int64) int64 {
	n := &p.Nodes[v]
	if !n.alignsPorts() || !validIndex(v, len(p.In)) || !validIndex(v, len(p.Out)) {
		return 0
	}
	edges := p.In[v]
	if len(edges) == 0 {
		edges = p.Out[v]
	} else if len(p.Out[v]) > 0 {
		return 0
	}
	if len(edges) < 2 {
		return 0
	}
	span := portSpan{int64(x[v]) - int64(n.W)/2, int64(n.W), int64(len(edges)), int64(p.PortGap)}
	dx := span.outsideGutter(p, x, v, edges)
	if dx > span.width-span.width/2 || span.left+span.width+dx > right {
		return 0
	}
	return dx
}

func (span portSpan) outsideGutter(p *Proper, x []int32, v int32, edges []int32) int64 {
	inset := max(int64(1), span.width/8)
	lo, hi := span.left+inset, span.left+span.width-inset
	if hi-span.column(span.count-2) < span.gap {
		return 0
	}
	var dx int64
	for _, id := range edges {
		e := p.Edges[id]
		u := portNeighbour(p, v, id)
		if p.Nodes[u].Label == nil || !validIndex(e.Original, len(p.Original)) || p.Original[e.Original].Reversed {
			return 0
		}
		anchor := int64(x[u]) - int64(p.Nodes[u].W)/2
		if anchor < lo {
			continue
		}
		if anchor <= hi || dx != 0 {
			return 0
		}
		dx = anchor - hi
	}
	return dx
}
