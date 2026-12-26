package layout

import (
	"math"
	"strings"

	"github.com/gosuda/elegant-mermaid/internal/gen"
	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/measure"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

var flowchartKinds = map[string]string{
	"rounded": "rounded", "roundedRect": "rounded", "iconRounded": "rounded", "state": "rounded",
	"bpmn-activity": "rounded", "delay": "rounded", "bow-rect": "rounded", "curv-trap": "rounded",
	"console": "rounded", "browser": "rounded",
	"stadium":    "stadium",
	"subroutine": "subroutine", "fr-rect": "subroutine",
	"cylinder": "cylinder", "cyl": "cylinder", "h-cyl": "cylinder", "bpmn-data-store": "cylinder",
	"lin-cyl": "lin-cyl",
	"diamond": "diamond", "diam": "diamond", "bpmn-gateway": "diamond",
	"circle": "circle", "sm-circ": "circle", "f-circ": "circle", "cross-circ": "circle", "iconCircle": "circle",
	"bpmn-start": "circle", "bpmn-end": "circle",
	"doublecircle": "doublecircle", "dbl-circ": "doublecircle", "fr-circ": "doublecircle",
	"bpmn-intermediate": "doublecircle", "bpmn-boundary": "doublecircle",
	"ellipse": "ellipse",
	"hexagon": "hexagon", "hex": "hexagon",
	"lean_right": "lean-r", "lean-r": "lean-r",
	"lean_left": "lean-l", "lean-l": "lean-l",
	"trapezoid": "trap-b", "trap-b": "trap-b",
	"inv_trapezoid": "trap-t", "trap-t": "trap-t",
	"odd":     "odd",
	"doc":     "doc",
	"lin-doc": "lin-doc",
}

func flowchartKind(shape string) string {
	base, _, _ := strings.Cut(shape, ":")
	return flowchartKinds[base]
}

func flowchartConst(profile scene.Profile, name string) (int32, error) {
	key := profile.String() + "." + name
	for i := range gen.LayoutConst {
		if gen.LayoutConst[i].Name == key {
			return gen.LayoutConst[i].Value, nil
		}
	}
	return 0, geom.ErrDomain
}

func flowchartCheckedI32(v int64) (int32, error) {
	if v < math.MinInt32 || v > math.MaxInt32 {
		return 0, geom.ErrOverflow
	}
	return int32(v), nil
}

func flowchartMeasureInput(in Input) (measure.Metric, int32, int32, error) {
	options := resolveOptions(in.Options)
	metric := measure.ForRole(measure.RoleLabel)
	if in.Profile == scene.ProfileCell {
		metric = measure.CellMetric()
	}
	metric = metric.WithFontFamily(options.FontFamily)
	maxWidth := int32(0)
	if in.Profile == scene.ProfileCell {
		maxWidth = options.MaxWidth
	}
	lineH, err := flowchartConst(in.Profile, "line_h")
	if err != nil {
		return measure.Metric{}, 0, 0, err
	}
	return metric, maxWidth, lineH, nil
}

func flowchartCustomSize(in Input, b Box, metric measure.Metric, target int32, lineH int32) (geom.Size, bool, error) {
	if b.Role != scene.RoleNode || !b.Exclusive {
		return geom.Size{}, false, nil
	}
	kind := flowchartKind(b.Shape)
	if !flowchartNeedsSize(in.Profile, kind) {
		return geom.Size{}, false, nil
	}
	lines, err := measure.StyledLines(boxText(in, b), target, metric)
	if err != nil {
		return geom.Size{}, false, err
	}
	var tw int64
	for _, l := range lines {
		tw = max(tw, int64(l.Width))
	}
	sz, err := flowchartSizeForKind(in.Profile, kind, tw, int64(len(lines))*int64(lineH))
	if err != nil {
		return geom.Size{}, false, err
	}
	return sz, true, nil
}

func flowchartWithSizes(in Input) (Input, error) {
	if len(in.Sizes) > 0 {
		return in, nil
	}
	metric, maxWidth, lineH, err := flowchartMeasureInput(in)
	if err != nil {
		return in, err
	}
	target := measure.WrapTarget(metric.Profile, 0, maxWidth)
	sizes := make([]geom.Size, len(in.Boxes))
	anyCustom := false
	for i, b := range in.Boxes {
		sz, custom, err := flowchartCustomSize(in, b, metric, target, lineH)
		if err != nil {
			return in, err
		}
		if custom {
			sizes[i] = sz
			anyCustom = true
		}
	}
	if anyCustom {
		in.Sizes = sizes
	}
	return in, nil
}

func flowchartNeedsSize(profile scene.Profile, kind string) bool {
	switch kind {
	case "", "rounded":
		return false
	case "cylinder", "lin-cyl", "doublecircle":
		return profile == scene.ProfileVector
	default:
		return true
	}
}

type flowchartSizeConst struct {
	padX   int64
	padY   int64
	border int64
	minW   int64
	minH   int64
}

func flowchartSizeConsts(profile scene.Profile) (flowchartSizeConst, error) {
	padX32, err := flowchartConst(profile, "node_pad_x")
	if err != nil {
		return flowchartSizeConst{}, err
	}
	padY32, err := flowchartConst(profile, "node_pad_y")
	if err != nil {
		return flowchartSizeConst{}, err
	}
	border32, err := flowchartConst(profile, "node_border")
	if err != nil {
		return flowchartSizeConst{}, err
	}
	minW32, err := flowchartConst(profile, "node_min_w")
	if err != nil {
		return flowchartSizeConst{}, err
	}
	minH32, err := flowchartConst(profile, "node_min_h")
	if err != nil {
		return flowchartSizeConst{}, err
	}
	return flowchartSizeConst{padX: int64(padX32), padY: int64(padY32), border: int64(border32), minW: int64(minW32), minH: int64(minH32)}, nil
}

func flowchartCircleSize(profile scene.Profile, kind string, c flowchartSizeConst, baseW, baseH, tw, th int64) (int64, int64, error) {
	if profile == scene.ProfileCell {
		return max(baseW+2, 5), max(baseH+2, 4), nil
	}
	iw, ih := tw+2*c.padX, th+2*c.padY
	root, err := geom.Isqrt(iw*iw + ih*ih)
	if err != nil {
		return 0, 0, err
	}
	ring := int64(2)
	if kind == "doublecircle" {
		ring = 514
	}
	raw := root + ring
	d := max(raw+(raw%2), max(c.minW, c.minH))
	return d, d, nil
}

func flowchartEllipseSize(profile scene.Profile, c flowchartSizeConst, baseW, baseH, tw, th int64) (int64, int64) {
	if profile == scene.ProfileCell {
		return max(baseW+2, 5), max(baseH+2, 4)
	}
	iw, ih := tw+2*c.padX, th+2*c.padY
	rw := geom.FloorDiv(iw*91, 64) + 2*c.border
	rh := geom.FloorDiv(ih*91, 64) + 2*c.border
	return max(rw+(rw%2), c.minW), max(rh+(rh%2), c.minH)
}

func flowchartRawSize(profile scene.Profile, kind string, c flowchartSizeConst, tw, th int64) (int64, int64, error) {
	baseW := max(tw+2*c.padX+2*c.border, c.minW)
	baseH := max(th+2*c.padY+2*c.border, c.minH)
	switch kind {
	case "stadium":
		side := max(c.padX, baseH/2)
		return max(tw+2*side+2*c.border, c.minW), baseH, nil
	case "subroutine":
		return max(tw+4*c.padX+2*c.border, c.minW), baseH, nil
	case "cylinder", "lin-cyl":
		return baseW, max(th+2*c.padY+2*c.border+768, c.minH), nil
	case "diamond":
		return max(2*tw+2*c.padX+2*c.border, c.minW), max(2*th+2*c.padY+2*c.border, c.minH), nil
	case "circle", "doublecircle":
		return flowchartCircleSize(profile, kind, c, baseW, baseH, tw, th)
	case "ellipse":
		w, h := flowchartEllipseSize(profile, c, baseW, baseH, tw, th)
		return w, h, nil
	case "hexagon", "lean-r", "lean-l", "trap-b", "trap-t", "odd":
		inset := baseH / 2
		return max(tw+2*c.padX+2*inset+2*c.border, c.minW), baseH, nil
	case "doc", "lin-doc":
		extraX := int64(0)
		if kind == "lin-doc" {
			extraX = c.padX
		}
		return max(tw+2*c.padX+extraX+2*c.border, c.minW), baseH + baseH/7, nil
	default:
		return baseW, baseH, nil
	}
}

func flowchartSizeForKind(profile scene.Profile, kind string, tw, th int64) (geom.Size, error) {
	c, err := flowchartSizeConsts(profile)
	if err != nil {
		return geom.Size{}, err
	}
	w, h, err := flowchartRawSize(profile, kind, c, tw, th)
	if err != nil {
		return geom.Size{}, err
	}
	w32, err := flowchartCheckedI32(w)
	if err != nil {
		return geom.Size{}, err
	}
	h32, err := flowchartCheckedI32(h)
	if err != nil {
		return geom.Size{}, err
	}
	return geom.Size{W: w32, H: h32}, nil
}

func flowchartShapeScene(in Input, s *scene.Scene) error {
	for _, group := range s.Groups {
		if group.Role != scene.GroupRoleNode {
			continue
		}
		node, bounds, ok := agentflowNodeBounds(in, *s, group.Owner)
		if !ok {
			continue
		}
		kind := flowchartKind(node.Shape)
		if kind == "" {
			continue
		}
		shapes, err := flowchartOutline(kind, bounds, in.Profile)
		if err != nil {
			return err
		}
		for _, item := range group.Items {
			if text, isText := item.(*scene.Text); isText {
				shapes = append(shapes, text)
			}
		}
		group.Items = shapes
	}
	return nil
}

func flowchartPolygonOutline(kind string, rect geom.Rect) ([]scene.Primitive, bool) {
	nodeStyle := scene.Shape{Style: "node"}
	right := rect.X + rect.W
	bottom := rect.Y + rect.H
	cx := rect.X + rect.W/2
	cy := rect.Y + rect.H/2
	inset := min(rect.H/2, rect.W/4)
	pt := func(x, y int32) geom.Point { return geom.Point{X: x, Y: y} }
	poly := func(ps ...geom.Point) []scene.Primitive {
		return []scene.Primitive{&scene.Polygon{Shape: nodeStyle, Points: ps}}
	}
	switch kind {
	case "diamond":
		return poly(pt(cx, rect.Y), pt(right, cy), pt(cx, bottom), pt(rect.X, cy)), true
	case "hexagon":
		return poly(pt(rect.X+inset, rect.Y), pt(right-inset, rect.Y), pt(right, cy), pt(right-inset, bottom), pt(rect.X+inset, bottom), pt(rect.X, cy)), true
	case "lean-r":
		return poly(pt(rect.X+inset, rect.Y), pt(right, rect.Y), pt(right-inset, bottom), pt(rect.X, bottom)), true
	case "lean-l":
		return poly(pt(rect.X, rect.Y), pt(right-inset, rect.Y), pt(right, bottom), pt(rect.X+inset, bottom)), true
	case "trap-b":
		return poly(pt(rect.X+inset, rect.Y), pt(right-inset, rect.Y), pt(right, bottom), pt(rect.X, bottom)), true
	case "trap-t":
		return poly(pt(rect.X, rect.Y), pt(right, rect.Y), pt(right-inset, bottom), pt(rect.X+inset, bottom)), true
	case "odd":
		return poly(pt(rect.X, rect.Y), pt(right, rect.Y), pt(right, bottom), pt(rect.X, bottom), pt(rect.X+inset, cy)), true
	}
	return nil, false
}

func flowchartRoundedOutline(kind string, rect geom.Rect, profile scene.Profile) ([]scene.Primitive, bool, error) {
	nodeStyle := scene.Shape{Style: "node"}
	switch kind {
	case "rounded":
		r, err := flowchartConst(profile, "corner_radius")
		if err != nil {
			return nil, true, err
		}
		return []scene.Primitive{&scene.RoundRect{Shape: nodeStyle, Rect: rect, R: r}}, true, nil
	case "stadium":
		r := int32(0)
		if profile == scene.ProfileVector {
			r = min(rect.W, rect.H) / 2
		}
		return []scene.Primitive{&scene.RoundRect{Shape: nodeStyle, Rect: rect, R: r}}, true, nil
	}
	return nil, false, nil
}

func flowchartEllipseOutline(kind string, rect geom.Rect, profile scene.Profile) ([]scene.Primitive, bool) {
	nodeStyle := scene.Shape{Style: "node"}
	ruleStyle := scene.Shape{Style: "rule"}
	cx := rect.X + rect.W/2
	cy := rect.Y + rect.H/2
	switch kind {
	case "circle", "ellipse":
		return []scene.Primitive{&scene.Ellipse{Shape: nodeStyle, CX: cx, CY: cy, RX: rect.W / 2, RY: rect.H / 2}}, true
	case "doublecircle":
		if profile == scene.ProfileCell {
			return []scene.Primitive{&scene.Rect{Shape: scene.Shape{Style: "node", Line: scene.LineDouble}, Rect: rect}}, true
		}
		rx, ry := rect.W/2, rect.H/2
		return []scene.Primitive{
			&scene.Ellipse{Shape: nodeStyle, CX: cx, CY: cy, RX: rx, RY: ry},
			&scene.Ellipse{Shape: ruleStyle, CX: cx, CY: cy, RX: max(1, rx-256), RY: max(1, ry-256)},
		}, true
	}
	return nil, false
}

func flowchartOutline(kind string, rect geom.Rect, profile scene.Profile) ([]scene.Primitive, error) {
	nodeStyle := scene.Shape{Style: "node"}
	if items, ok := flowchartPolygonOutline(kind, rect); ok {
		return items, nil
	}
	if items, ok, err := flowchartRoundedOutline(kind, rect, profile); ok || err != nil {
		return items, err
	}
	if items, ok := flowchartEllipseOutline(kind, rect, profile); ok {
		return items, nil
	}
	switch kind {
	case "subroutine":
		return flowchartSubroutine(rect, profile)
	case "cylinder", "lin-cyl":
		return flowchartCylinder(rect, profile, kind == "lin-cyl"), nil
	case "doc":
		return flowchartDocument(rect, false)
	case "lin-doc":
		return flowchartDocument(rect, true)
	default:
		return []scene.Primitive{&scene.Rect{Shape: nodeStyle, Rect: rect}}, nil
	}
}

func flowchartSubroutine(rect geom.Rect, profile scene.Profile) ([]scene.Primitive, error) {
	nodeStyle := scene.Shape{Style: "node"}
	ruleStyle := scene.Shape{Style: "rule"}
	if profile == scene.ProfileCell {
		inset := min(int32(1), rect.W/3)
		bot := max(rect.Y, rect.Y+rect.H-1)
		leftX := rect.X + inset
		rightX := max(leftX, rect.X+rect.W-1-inset)
		return []scene.Primitive{
			&scene.Rect{Shape: nodeStyle, Rect: rect},
			&scene.Polyline{Shape: ruleStyle, Points: []geom.Point{{X: leftX, Y: rect.Y}, {X: leftX, Y: bot}}},
			&scene.Polyline{Shape: ruleStyle, Points: []geom.Point{{X: rightX, Y: rect.Y}, {X: rightX, Y: bot}}},
		}, nil
	}
	padX, err := flowchartConst(profile, "node_pad_x")
	if err != nil {
		return nil, err
	}
	inset := min(padX, rect.W/3)
	right, bottom := rect.X+rect.W, rect.Y+rect.H
	return []scene.Primitive{
		&scene.Rect{Shape: nodeStyle, Rect: rect},
		&scene.Polyline{Shape: ruleStyle, Points: []geom.Point{{X: rect.X + inset, Y: rect.Y}, {X: rect.X + inset, Y: bottom}}},
		&scene.Polyline{Shape: ruleStyle, Points: []geom.Point{{X: right - inset, Y: rect.Y}, {X: right - inset, Y: bottom}}},
	}, nil
}

func flowchartCylinder(rect geom.Rect, profile scene.Profile, lined bool) []scene.Primitive {
	nodeStyle := scene.Shape{Style: "node"}
	ruleStyle := scene.Shape{Style: "rule"}
	if profile == scene.ProfileCell {
		return []scene.Primitive{&scene.RoundRect{Shape: nodeStyle, Rect: rect, R: 0}}
	}
	right, bottom := rect.X+rect.W, rect.Y+rect.H
	rx := rect.W / 2
	cx := rect.X + rx
	ry := min(int32(384), rect.H/4)
	topY, botY := rect.Y+ry, bottom-ry
	dx := int32(geom.FloorDiv(int64(rx)*18097, 32768))
	dy := int32(geom.FloorDiv(int64(ry)*18097, 32768))
	pt := func(x, y int32) geom.Point { return geom.Point{X: x, Y: y} }
	rim := func(y int32) scene.Primitive {
		return &scene.Path{
			Shape: ruleStyle,
			Commands: []scene.Command{
				&scene.MoveTo{P: pt(rect.X, y)},
				&scene.CubicTo{C1: pt(rect.X, y+dy), C2: pt(cx-dx, y+ry), P: pt(cx, y+ry)},
				&scene.CubicTo{C1: pt(cx+dx, y+ry), C2: pt(right, y+dy), P: pt(right, y)},
			},
		}
	}
	items := []scene.Primitive{
		&scene.Path{
			Shape: nodeStyle,
			Commands: []scene.Command{
				&scene.MoveTo{P: pt(rect.X, topY)},
				&scene.CubicTo{C1: pt(rect.X, topY-dy), C2: pt(cx-dx, rect.Y), P: pt(cx, rect.Y)},
				&scene.CubicTo{C1: pt(cx+dx, rect.Y), C2: pt(right, topY-dy), P: pt(right, topY)},
				&scene.LineTo{P: pt(right, botY)},
				&scene.CubicTo{C1: pt(right, botY+dy), C2: pt(cx+dx, bottom), P: pt(cx, bottom)},
				&scene.CubicTo{C1: pt(cx-dx, bottom), C2: pt(rect.X, botY+dy), P: pt(rect.X, botY)},
				&scene.ClosePath{},
			},
		},
		rim(topY),
	}
	if lined {
		items = append(items, rim(topY+ry/2))
	}
	return items
}

func flowchartDocument(rect geom.Rect, lined bool) ([]scene.Primitive, error) {
	items, err := agentflowDocumentOutline(rect)
	if err != nil || lined {
		return items, err
	}
	return items[:1], nil
}
