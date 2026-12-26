package layout

import (
	"math"
	"strings"

	"github.com/gosuda/elegant-mermaid/internal/gen"
	"github.com/gosuda/elegant-mermaid/internal/geom"
	"github.com/gosuda/elegant-mermaid/internal/measure"
	"github.com/gosuda/elegant-mermaid/internal/scene"
)

func flowchartKind(shape string) string {
	base, _, _ := strings.Cut(shape, ":")
	switch base {
	case "", "rect", "squareRect", "icon", "iconSquare", "imageSquare", "labelRect", "text":
		return ""
	case "rounded", "roundedRect", "iconRounded", "state", "bpmn-activity", "delay", "bow-rect", "curv-trap", "console", "browser":
		return "rounded"
	case "stadium":
		return "stadium"
	case "subroutine", "fr-rect":
		return "subroutine"
	case "cylinder", "cyl", "h-cyl", "bpmn-data-store":
		return "cylinder"
	case "lin-cyl":
		return "lin-cyl"
	case "diamond", "diam", "bpmn-gateway":
		return "diamond"
	case "circle", "sm-circ", "f-circ", "cross-circ", "iconCircle", "bpmn-start", "bpmn-end":
		return "circle"
	case "doublecircle", "dbl-circ", "fr-circ", "bpmn-intermediate", "bpmn-boundary":
		return "doublecircle"
	case "ellipse":
		return "ellipse"
	case "hexagon", "hex":
		return "hexagon"
	case "lean_right", "lean-r":
		return "lean-r"
	case "lean_left", "lean-l":
		return "lean-l"
	case "trapezoid", "trap-b":
		return "trap-b"
	case "inv_trapezoid", "trap-t":
		return "trap-t"
	case "odd":
		return "odd"
	case "doc":
		return "doc"
	case "lin-doc":
		return "lin-doc"
	default:
		return ""
	}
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

func flowchartWithSizes(in Input) (Input, error) {
	if len(in.Sizes) > 0 {
		return in, nil
	}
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
	target := measure.WrapTarget(metric.Profile, 0, maxWidth)
	lineH, err := flowchartConst(in.Profile, "line_h")
	if err != nil {
		return in, err
	}
	var sizes []geom.Size
	anyCustom := false
	for i, b := range in.Boxes {
		var sz geom.Size
		if b.Role == scene.RoleNode && b.Exclusive {
			kind := flowchartKind(b.Shape)
			if flowchartNeedsSize(in.Profile, kind) {
				lines, err := measure.StyledLines(boxText(in, b), target, metric)
				if err != nil {
					return in, err
				}
				var tw int64
				for _, l := range lines {
					tw = max(tw, int64(l.Width))
				}
				th := int64(len(lines)) * int64(lineH)
				sz, err = flowchartSizeForKind(in.Profile, kind, tw, th)
				if err != nil {
					return in, err
				}
				anyCustom = true
			}
		}
		if sizes == nil && anyCustom {
			sizes = make([]geom.Size, i, len(in.Boxes))
		}
		if sizes != nil {
			sizes = append(sizes, sz)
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

func flowchartSizeForKind(profile scene.Profile, kind string, tw, th int64) (geom.Size, error) {
	padX32, err := flowchartConst(profile, "node_pad_x")
	if err != nil {
		return geom.Size{}, err
	}
	padY32, err := flowchartConst(profile, "node_pad_y")
	if err != nil {
		return geom.Size{}, err
	}
	border32, err := flowchartConst(profile, "node_border")
	if err != nil {
		return geom.Size{}, err
	}
	minW32, err := flowchartConst(profile, "node_min_w")
	if err != nil {
		return geom.Size{}, err
	}
	minH32, err := flowchartConst(profile, "node_min_h")
	if err != nil {
		return geom.Size{}, err
	}
	padX, padY, border := int64(padX32), int64(padY32), int64(border32)
	minW, minH := int64(minW32), int64(minH32)
	baseW := max(tw+2*padX+2*border, minW)
	baseH := max(th+2*padY+2*border, minH)
	var w, h int64
	switch kind {
	case "stadium":
		side := max(padX, baseH/2)
		w, h = max(tw+2*side+2*border, minW), baseH
	case "subroutine":
		w, h = max(tw+4*padX+2*border, minW), baseH
	case "cylinder", "lin-cyl":
		w, h = baseW, max(th+2*padY+2*border+768, minH)
	case "diamond":
		w = max(2*tw+2*padX+2*border, minW)
		h = max(2*th+2*padY+2*border, minH)
	case "circle", "doublecircle":
		if profile == scene.ProfileCell {
			w, h = max(baseW+2, 5), max(baseH+2, 4)
			break
		}
		iw, ih := tw+2*padX, th+2*padY
		root, err := geom.Isqrt(iw*iw + ih*ih)
		if err != nil {
			return geom.Size{}, err
		}
		ring := int64(2)
		if kind == "doublecircle" {
			ring = 514
		}
		raw := root + ring
		d := max(raw+(raw%2), max(minW, minH))
		w, h = d, d
	case "ellipse":
		if profile == scene.ProfileCell {
			w, h = max(baseW+2, 5), max(baseH+2, 4)
			break
		}
		iw, ih := tw+2*padX, th+2*padY
		rw := geom.FloorDiv(iw*91, 64) + 2*border
		rh := geom.FloorDiv(ih*91, 64) + 2*border
		w = max(rw+(rw%2), minW)
		h = max(rh+(rh%2), minH)
	case "hexagon", "lean-r", "lean-l", "trap-b", "trap-t", "odd":
		inset := baseH / 2
		w, h = max(tw+2*padX+2*inset+2*border, minW), baseH
	case "doc", "lin-doc":
		extraX := int64(0)
		if kind == "lin-doc" {
			extraX = padX
		}
		w, h = max(tw+2*padX+extraX+2*border, minW), baseH+baseH/7
	default:
		w, h = baseW, baseH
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

func flowchartOutline(kind string, rect geom.Rect, profile scene.Profile) ([]scene.Primitive, error) {
	nodeStyle := scene.Shape{Style: "node"}
	ruleStyle := scene.Shape{Style: "rule"}
	right := rect.X + rect.W
	bottom := rect.Y + rect.H
	cx := rect.X + rect.W/2
	cy := rect.Y + rect.H/2
	pt := func(x, y int32) geom.Point { return geom.Point{X: x, Y: y} }
	poly := func(ps ...geom.Point) []scene.Primitive {
		return []scene.Primitive{&scene.Polygon{Shape: nodeStyle, Points: ps}}
	}
	inset := min(rect.H/2, rect.W/4)
	switch kind {
	case "rounded":
		r, err := flowchartConst(profile, "corner_radius")
		if err != nil {
			return nil, err
		}
		return []scene.Primitive{&scene.RoundRect{Shape: nodeStyle, Rect: rect, R: r}}, nil
	case "stadium":
		r := int32(0)
		if profile == scene.ProfileVector {
			r = min(rect.W, rect.H) / 2
		}
		return []scene.Primitive{&scene.RoundRect{Shape: nodeStyle, Rect: rect, R: r}}, nil
	case "subroutine":
		return flowchartSubroutine(rect, profile)
	case "cylinder", "lin-cyl":
		return flowchartCylinder(rect, profile, kind == "lin-cyl"), nil
	case "diamond":
		return poly(pt(cx, rect.Y), pt(right, cy), pt(cx, bottom), pt(rect.X, cy)), nil
	case "circle", "ellipse":
		return []scene.Primitive{&scene.Ellipse{Shape: nodeStyle, CX: cx, CY: cy, RX: rect.W / 2, RY: rect.H / 2}}, nil
	case "doublecircle":
		if profile == scene.ProfileCell {
			return []scene.Primitive{&scene.Rect{Shape: scene.Shape{Style: "node", Line: scene.LineDouble}, Rect: rect}}, nil
		}
		rx, ry := rect.W/2, rect.H/2
		return []scene.Primitive{
			&scene.Ellipse{Shape: nodeStyle, CX: cx, CY: cy, RX: rx, RY: ry},
			&scene.Ellipse{Shape: ruleStyle, CX: cx, CY: cy, RX: max(1, rx-256), RY: max(1, ry-256)},
		}, nil
	case "hexagon":
		return poly(pt(rect.X+inset, rect.Y), pt(right-inset, rect.Y), pt(right, cy), pt(right-inset, bottom), pt(rect.X+inset, bottom), pt(rect.X, cy)), nil
	case "lean-r":
		return poly(pt(rect.X+inset, rect.Y), pt(right, rect.Y), pt(right-inset, bottom), pt(rect.X, bottom)), nil
	case "lean-l":
		return poly(pt(rect.X, rect.Y), pt(right-inset, rect.Y), pt(right, bottom), pt(rect.X+inset, bottom)), nil
	case "trap-b":
		return poly(pt(rect.X+inset, rect.Y), pt(right-inset, rect.Y), pt(right, bottom), pt(rect.X, bottom)), nil
	case "trap-t":
		return poly(pt(rect.X, rect.Y), pt(right, rect.Y), pt(right-inset, bottom), pt(rect.X+inset, bottom)), nil
	case "odd":
		return poly(pt(rect.X, rect.Y), pt(right, rect.Y), pt(right, bottom), pt(rect.X, bottom), pt(rect.X+inset, cy)), nil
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
