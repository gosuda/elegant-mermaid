package chart

import (
	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/measure"
	chartmodel "github.com/gosuda/elegant-mermaid/internal/model/chart"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

const seriesCount = 12

type segment struct{ x0, y0, x1, y1 int64 }

func pointOf(x, y int64) (geom.Point, error) {
	px, err := i32(x)
	if err != nil {
		return geom.Point{}, err
	}
	py, err := i32(y)
	if err != nil {
		return geom.Point{}, err
	}
	return geom.Point{X: px, Y: py}, nil
}

func polygonPoints(coords [][2]int64) ([]geom.Point, error) {
	pts := make([]geom.Point, len(coords))
	for i, c := range coords {
		pt, err := pointOf(c[0], c[1])
		if err != nil {
			return nil, err
		}
		pts[i] = pt
	}
	return pts, nil
}

func xyAbs(v int64) int64 {
	if v < 0 {
		return -v
	}
	return v
}

func barShape(plot int) scene.Shape {
	return scene.Shape{Style: "series", Series: uint8(plot % seriesCount)}
}

func lineShape(plot int) scene.Shape {
	lines := [...]scene.LineStyle{scene.LineSolid, scene.LineDashed, scene.LineDotted}
	return scene.Shape{Style: "series-line", Series: uint8(plot % seriesCount), Width: scene.Width{Kind: scene.WidthEmphasis}, Line: lines[plot%len(lines)]}
}

func pointMarkerShape(plot int) scene.Shape {
	return scene.Shape{Style: "series-line", Series: uint8(plot % seriesCount), Width: scene.Width{Kind: scene.WidthEmphasis}, Line: scene.LineSolid}
}

func ellipsePointMarker(plate, stroke scene.Shape, cx, cy, r int64) ([]scene.Primitive, error) {
	center, err := pointOf(cx, cy)
	if err != nil {
		return nil, err
	}
	rx, err := i32(r)
	if err != nil {
		return nil, err
	}
	return []scene.Primitive{
		&scene.Ellipse{Shape: plate, CX: center.X, CY: center.Y, RX: rx, RY: rx},
		&scene.Ellipse{Shape: stroke, CX: center.X, CY: center.Y, RX: rx, RY: rx},
	}, nil
}

func polygonPointMarker(plate, stroke scene.Shape, coords [][2]int64) ([]scene.Primitive, error) {
	pts, err := polygonPoints(coords)
	if err != nil {
		return nil, err
	}
	return []scene.Primitive{
		&scene.Polygon{Shape: plate, Points: pts},
		&scene.Polygon{Shape: stroke, Points: pts},
	}, nil
}

func (p *xyPlan) pointMarker(plot int, cx, cy int64) ([]scene.Primitive, error) {
	r := geom.FloorDiv(2*p.c.legendMarker, 7)
	d := geom.FloorDiv(p.c.legendMarker, 3)
	if r <= 0 || d <= 0 {
		return nil, nil
	}
	plate := scene.Shape{Style: "plate"}
	stroke := pointMarkerShape(plot)
	switch (plot / 3) % 4 {
	case 0:
		return ellipsePointMarker(plate, stroke, cx, cy, r)
	case 1:
		return polygonPointMarker(plate, stroke, [][2]int64{
			{cx - r, cy - r},
			{cx + r, cy - r},
			{cx + r, cy + r},
			{cx - r, cy + r},
		})
	case 2:
		return polygonPointMarker(plate, stroke, [][2]int64{
			{cx, cy - d},
			{cx + d, cy},
			{cx, cy + d},
			{cx - d, cy},
		})
	default:
		return polygonPointMarker(plate, stroke, [][2]int64{
			{cx, cy - d},
			{cx + d, cy + r},
			{cx - d, cy + r},
		})
	}
}

func (p *xyPlan) axisSegments(a *axis) []segment {
	sp, edge := a.space, p.c.edge
	var out []segment
	switch a.position {
	case posBottom:
		y := a.area.y + geom.FloorDiv(sp.line, 2)
		out = append(out, segment{a.r0, y, a.r1 - edge, y})
		for k := range a.count() {
			x := a.tickPosition(k, edge)
			out = append(out, segment{x, y, x, a.area.y + sp.line + sp.tick - edge})
		}
	case posLeft:
		x := a.area.x + a.area.w - sp.line + geom.FloorDiv(sp.line, 2)
		out = append(out, segment{x, a.r0, x, a.r1 - edge})
		for k := range a.count() {
			y := a.tickPosition(k, edge)
			out = append(out, segment{x, y, a.area.x + a.area.w - sp.line - sp.tick, y})
		}
	default:
		y := a.area.y + a.area.h - sp.line + geom.FloorDiv(sp.line, 2)
		out = append(out, segment{a.r0, y, a.r1 - edge, y})
		for k := range a.count() {
			x := a.tickPosition(k, edge)
			out = append(out, segment{x, y, x, a.area.y + a.area.h - sp.line - sp.tick})
		}
	}
	return out
}

func (p *xyPlan) axisPrimitives(a *axis) ([]scene.Primitive, error) {
	var out []scene.Primitive
	for i, s := range p.axisSegments(a) {
		isLine := i == 0
		if (isLine && a.space.line == 0) || (!isLine && a.space.tick == 0) || (s.x0 == s.x1 && s.y0 == s.y1) {
			continue
		}
		from, err := pointOf(s.x0, s.y0)
		if err != nil {
			return nil, err
		}
		to, err := pointOf(s.x1, s.y1)
		if err != nil {
			return nil, err
		}
		out = append(out, &scene.Polyline{Shape: scene.Shape{Style: "rule"}, Points: []geom.Point{from, to}})
	}
	return out, nil
}

func (p *xyPlan) selectAxisLabels() error {
	if p.cell {
		return nil
	}
	var xTicks, yTicks []int
	var blockers []geom.Rect
	for i, s := range p.specs {
		if !p.shown[i] {
			continue
		}
		switch s.kind {
		case labelXTick:
			xTicks = append(xTicks, i)
		case labelYTick:
			yTicks = append(yTicks, i)
		case labelTitle, labelXTitle, labelYTitle:
			blockers = append(blockers, p.labelRects[i])
		}
	}
	ticks := tickSelection{rects: p.labelRects, shown: p.shown, blockers: blockers}
	x, y := geom.AxisX, geom.AxisY
	if p.horizontal() {
		x, y = y, x
	}
	if err := ticks.selectAxis(x, xTicks); err != nil {
		return err
	}
	return ticks.selectAxis(y, yTicks)
}

func (p *xyPlan) groups() ([]*scene.Group, error) {
	if err := p.selectAxisLabels(); err != nil {
		return nil, err
	}
	var groups []*scene.Group
	var axes []scene.Primitive
	for _, a := range []*axis{&p.x, &p.y} {
		items, err := p.axisPrimitives(a)
		if err != nil {
			return nil, err
		}
		axes = append(axes, items...)
	}
	if len(axes) > 0 {
		groups = append(groups, &scene.Group{Role: scene.GroupRoleDecor, Items: axes})
	}
	for i, b := range p.boxes {
		items, err := p.boxItems(i, b)
		if err != nil {
			return nil, err
		}
		groups = append(groups, &scene.Group{Role: scene.GroupRoleNode, Owner: b.id, Items: items})
	}
	return groups, nil
}

func (p *xyPlan) boxItems(i int, b boxSpec) ([]scene.Primitive, error) {
	var items []scene.Primitive
	var err error
	switch {
	case b.isPlot:
		items, err = p.legendMarkers()
	case b.isLine:
		var path *scene.Path
		path, err = p.linePath(b.plot)
		if err == nil {
			var markers []scene.Primitive
			markers, err = p.lineMarkers(b.plot)
			items = append([]scene.Primitive{path}, markers...)
		}
	default:
		items = []scene.Primitive{&scene.Rect{Shape: barShape(b.plot), Rect: p.boxRects[i]}}
	}
	if err != nil {
		return nil, err
	}
	return append(items, p.textItems(b.id)...), nil
}

func (p *xyPlan) lineRuns(plot chartmodel.Plot) [][]chartmodel.Point {
	var runs [][]chartmodel.Point
	open := false
	for _, point := range plot.Points {
		switch {
		case !point.Present:
			open = false
		case open:
			runs[len(runs)-1] = append(runs[len(runs)-1], point)
		default:
			runs, open = append(runs, []chartmodel.Point{point}), true
		}
	}
	return runs
}

func (p *xyPlan) linePath(index int) (*scene.Path, error) {
	path := &scene.Path{Shape: lineShape(index)}
	for _, run := range p.lineRuns(p.xy.Plots[index]) {
		for j, point := range run {
			x, y := p.pointXY(point)
			at, err := pointOf(x, y)
			if err != nil {
				return nil, err
			}
			if j == 0 {
				path.Commands = append(path.Commands, &scene.MoveTo{P: at})
			}
			if j > 0 || len(run) == 1 {
				path.Commands = append(path.Commands, &scene.LineTo{P: at})
			}
		}
	}
	return path, nil
}

func drawLineMarker(j, runLength int, distance, spacing int64) bool {
	if j == 0 {
		return true
	}
	if j+1 == runLength {
		return distance >= spacing
	}
	return distance >= 2*spacing
}

func (p *xyPlan) lineRunMarkers(index int, run []chartmodel.Point) ([]scene.Primitive, error) {
	var out []scene.Primitive
	var lastX, lastY int64
	for j, point := range run {
		x, y := p.pointXY(point)
		if !drawLineMarker(j, len(run), max(xyAbs(x-lastX), xyAbs(y-lastY)), p.c.legendMarker) {
			continue
		}
		marker, err := p.pointMarker(index, x, y)
		if err != nil {
			return nil, err
		}
		out = append(out, marker...)
		lastX, lastY = x, y
	}
	return out, nil
}

func (p *xyPlan) lineMarkers(index int) ([]scene.Primitive, error) {
	if p.cell || p.c.legendMarker < 192 || len(p.boxRects) == 0 || int64(min(p.boxRects[0].W, p.boxRects[0].H)) < p.c.legendMarker {
		return nil, nil
	}
	var out []scene.Primitive
	for _, run := range p.lineRuns(p.xy.Plots[index]) {
		markers, err := p.lineRunMarkers(index, run)
		if err != nil {
			return nil, err
		}
		out = append(out, markers...)
	}
	return out, nil
}

func legendBarItem(index int, x, y int64, c consts) (scene.Primitive, error) {
	g, err := rect{x, y, c.legendMarker, c.legendMarker}.geom()
	if err != nil {
		return nil, err
	}
	return &scene.Rect{Shape: barShape(index), Rect: g}, nil
}

func (p *xyPlan) legendLineItems(index int, x, y int64) ([]scene.Primitive, error) {
	c := p.c
	middle := y + geom.FloorDiv(c.legendMarker, 2)
	from, err := pointOf(x, middle)
	if err != nil {
		return nil, err
	}
	to, err := pointOf(x+c.legendMarker-c.edge, middle)
	if err != nil {
		return nil, err
	}
	items := []scene.Primitive{&scene.Path{Shape: lineShape(index), Commands: []scene.Command{&scene.MoveTo{P: from}, &scene.LineTo{P: to}}}}
	if p.cell || c.legendMarker < 192 {
		return items, nil
	}
	marker, err := p.pointMarker(index, x+geom.FloorDiv(c.legendMarker-c.edge, 2), middle)
	if err != nil {
		return nil, err
	}
	return append(items, marker...), nil
}

func (p *xyPlan) legendMarkers() ([]scene.Primitive, error) {
	if !p.legendOn {
		return nil, nil
	}
	c := p.c
	var items []scene.Primitive
	for i, plot := range p.xy.Plots {
		row := p.legend.y + c.legendPad + int64(i)*(p.legendLH+c.itemGap)
		x, y := p.legend.x+c.legendPad, row+geom.FloorDiv(p.legendLH-c.legendMarker, 2)
		if plot.Kind == chartmodel.PlotBar {
			item, err := legendBarItem(i, x, y, c)
			if err != nil {
				return nil, err
			}
			items = append(items, item)
			continue
		}
		lineItems, err := p.legendLineItems(i, x, y)
		if err != nil {
			return nil, err
		}
		items = append(items, lineItems...)
	}
	return items, nil
}

func (p *xyPlan) textItems(owner string) []scene.Primitive {
	var items []scene.Primitive
	for i, s := range p.specs {
		if s.owner == owner && p.shown[i] {
			items = append(items, p.textItem(i))
		}
	}
	return items
}

func textRole(role measure.Role) scene.TextRole {
	switch role {
	case measure.RoleTitle:
		return scene.TextRoleTitle
	case measure.RoleBody:
		return scene.TextRoleBody
	}
	return scene.TextRoleLabel
}

func (p *xyPlan) textItem(i int) *scene.Text {
	s := p.specs[i]
	role, size := p.styleOf(s)
	style := "text"
	if s.kind == labelXTick || s.kind == labelYTick {
		style = "text-muted"
	}
	lines := make([][]scene.Run, len(p.texts[i].lines))
	for j, line := range p.texts[i].lines {
		for _, run := range line.Runs {
			lines[j] = append(lines[j], scene.Run{Text: run.Text, Bold: run.Bold, Italic: run.Italic})
		}
	}
	return &scene.Text{Rect: p.labelRects[i], Role: textRole(role), Size: size, Align: p.aligns[i], Style: style, Lines: lines}
}
