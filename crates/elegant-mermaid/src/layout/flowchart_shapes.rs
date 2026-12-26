use std::borrow::Cow;

use crate::layout::{
    input::{Box as InputBox, Input, SizeRule},
    layered::LayoutError,
};
use crate::{
    geom::{Point, Rect, Size, floor_div, sin_q15},
    measure,
    scene::{
        BoxRole, EllipseItem, GroupRole, Item, Line, PathCommand, PathItem, PolygonItem,
        PolylineItem, Profile, RectItem, RoundRectItem, Scene, Shape, ShapeStyle,
    },
};

pub(super) fn kind_of(shape: &str) -> &'static str {
    let base = shape.split_once(':').map_or(shape, |(head, _)| head);
    match base {
        "" | "rect" | "squareRect" | "icon" | "iconSquare" | "imageSquare" | "labelRect"
        | "text" => "",
        "rounded" | "roundedRect" | "iconRounded" | "state" | "bpmn-activity" | "delay"
        | "bow-rect" | "curv-trap" | "console" | "browser" => "rounded",
        "stadium" => "stadium",
        "subroutine" | "fr-rect" => "subroutine",
        "cylinder" | "cyl" | "h-cyl" | "bpmn-data-store" => "cylinder",
        "lin-cyl" => "lin-cyl",
        "diamond" | "diam" | "bpmn-gateway" => "diamond",
        "circle" | "sm-circ" | "f-circ" | "cross-circ" | "iconCircle" | "bpmn-start"
        | "bpmn-end" => "circle",
        "doublecircle" | "dbl-circ" | "fr-circ" | "bpmn-intermediate" | "bpmn-boundary" => {
            "doublecircle"
        }
        "ellipse" => "ellipse",
        "hexagon" | "hex" => "hexagon",
        "lean_right" | "lean-r" => "lean-r",
        "lean_left" | "lean-l" => "lean-l",
        "trapezoid" | "trap-b" => "trap-b",
        "inv_trapezoid" | "trap-t" => "trap-t",
        "odd" => "odd",
        "doc" => "doc",
        "lin-doc" => "lin-doc",
        _ => "",
    }
}

fn layout_const(profile: Profile, name: &str) -> Result<i32, LayoutError> {
    let key = format!("{}.{name}", profile.as_str());
    crate::r#gen::layoutconst::LAYOUT_CONST
        .iter()
        .find(|row| row.name == key)
        .map(|row| row.value)
        .ok_or(LayoutError::Domain)
}

fn checked_i32(v: i64) -> Result<i32, LayoutError> {
    i32::try_from(v).map_err(|_| LayoutError::Overflow)
}

fn needs_size(profile: Profile, kind: &str) -> bool {
    match kind {
        "" | "rounded" => false,
        "cylinder" | "lin-cyl" | "doublecircle" => profile == Profile::Vector,
        _ => true,
    }
}

fn box_text<'a>(input: &'a Input, b: &'a InputBox) -> &'a str {
    if let Some(label) = input.labels.iter().find(|l| l.owner == b.id) {
        return &label.text;
    }
    if !b.text.is_empty() {
        return &b.text;
    }
    &b.id
}

pub(super) fn with_sizes(input: &Input) -> Result<Cow<'_, Input>, LayoutError> {
    if !input.sizes.is_empty() {
        return Ok(Cow::Borrowed(input));
    }
    let profile = input.profile;
    let base_metric = if profile == Profile::Cell {
        measure::Metric::cell()
    } else {
        measure::Metric::for_role(measure::Role::Label)
    };
    let metric = crate::scene::configured_metric(base_metric, &input.options.config);
    let max_width = if profile == Profile::Cell {
        i32::try_from(input.options.max_width).map_err(|_| LayoutError::Overflow)?
    } else {
        0
    };
    let target = measure::wrap_target(metric, 0, max_width);
    let line_h = i64::from(layout_const(profile, "line_h")?);
    let mut sizes: Option<Vec<SizeRule>> = None;
    for (idx, b) in input.boxes.iter().enumerate() {
        let mut rule = SizeRule::Measured;
        if b.role == BoxRole::Node && b.exclusive {
            let kind = kind_of(&b.shape);
            if needs_size(profile, kind) {
                let lines = measure::styled_lines(box_text(input, b), target, metric)
                    .map_err(|_| LayoutError::Overflow)?;
                let tw = lines
                    .iter()
                    .map(|l| i64::from(l.width))
                    .max()
                    .unwrap_or(0);
                let count = i64::try_from(lines.len()).map_err(|_| LayoutError::Overflow)?;
                let th = count.checked_mul(line_h).ok_or(LayoutError::Overflow)?;
                let size = size_for_kind(profile, kind, tw, th)?;
                rule = SizeRule::Content(size);
                if sizes.is_none() {
                    let mut v = Vec::with_capacity(input.boxes.len());
                    v.resize(idx, SizeRule::Measured);
                    sizes = Some(v);
                }
            }
        }
        if let Some(v) = &mut sizes {
            v.push(rule);
        }
    }
    match sizes {
        None => Ok(Cow::Borrowed(input)),
        Some(v) => {
            let mut cloned = input.clone();
            cloned.sizes = v;
            Ok(Cow::Owned(cloned))
        }
    }
}

fn size_for_kind(profile: Profile, kind: &str, tw: i64, th: i64) -> Result<Size, LayoutError> {
    let pad_x = i64::from(layout_const(profile, "node_pad_x")?);
    let pad_y = i64::from(layout_const(profile, "node_pad_y")?);
    let border = i64::from(layout_const(profile, "node_border")?);
    let min_w = i64::from(layout_const(profile, "node_min_w")?);
    let min_h = i64::from(layout_const(profile, "node_min_h")?);
    let base_w = (tw + 2 * pad_x + 2 * border).max(min_w);
    let base_h = (th + 2 * pad_y + 2 * border).max(min_h);
    let (w, h) = match kind {
        "stadium" => {
            let side = pad_x.max(base_h / 2);
            ((tw + 2 * side + 2 * border).max(min_w), base_h)
        }
        "subroutine" => ((tw + 4 * pad_x + 2 * border).max(min_w), base_h),
        "cylinder" | "lin-cyl" => (base_w, (th + 2 * pad_y + 2 * border + 768).max(min_h)),
        "diamond" => (
            (2 * tw + 2 * pad_x + 2 * border).max(min_w),
            (2 * th + 2 * pad_y + 2 * border).max(min_h),
        ),
        "circle" | "doublecircle" => {
            if profile == Profile::Cell {
                ((base_w + 2).max(5), (base_h + 2).max(4))
            } else {
                let iw = i128::from(tw + 2 * pad_x);
                let ih = i128::from(th + 2 * pad_y);
                let root = i64::try_from((iw * iw + ih * ih).isqrt())
                    .map_err(|_| LayoutError::Overflow)?;
                let ring = if kind == "doublecircle" { 514 } else { 2 };
                let raw = root + ring;
                let d = (raw + (raw % 2)).max(min_w.max(min_h));
                (d, d)
            }
        }
        "ellipse" => {
            if profile == Profile::Cell {
                ((base_w + 2).max(5), (base_h + 2).max(4))
            } else {
                let iw = tw + 2 * pad_x;
                let ih = th + 2 * pad_y;
                let rw = floor_div(iw * 91, 64) + 2 * border;
                let rh = floor_div(ih * 91, 64) + 2 * border;
                ((rw + (rw % 2)).max(min_w), (rh + (rh % 2)).max(min_h))
            }
        }
        "hexagon" | "lean-r" | "lean-l" | "trap-b" | "trap-t" | "odd" => {
            let inset = base_h / 2;
            ((tw + 2 * pad_x + 2 * inset + 2 * border).max(min_w), base_h)
        }
        "doc" | "lin-doc" => {
            let extra_x = if kind == "lin-doc" { pad_x } else { 0 };
            (
                (tw + 2 * pad_x + extra_x + 2 * border).max(min_w),
                base_h + base_h / 7,
            )
        }
        _ => (base_w, base_h),
    };
    Ok(Size {
        w: checked_i32(w)?,
        h: checked_i32(h)?,
    })
}

pub(super) fn paint_scene(input: &Input, scene: &mut Scene) -> Result<(), LayoutError> {
    let placed: Vec<(String, Rect)> = scene
        .boxes()
        .iter()
        .map(|b| (b.id.clone(), b.rect))
        .collect();
    for group in scene.items_mut() {
        if group.role != GroupRole::Node {
            continue;
        }
        let Some(node) = input
            .boxes
            .iter()
            .find(|b| b.id == group.owner && b.role == BoxRole::Node)
        else {
            continue;
        };
        let kind = kind_of(&node.shape);
        if kind.is_empty() {
            continue;
        }
        let Some((_, rect)) = placed.iter().find(|(id, _)| *id == group.owner) else {
            continue;
        };
        let mut items = outline(kind, *rect, input.profile)?;
        for item in group.items.drain(..) {
            if matches!(item, Item::Text(_)) {
                items.push(item);
            }
        }
        group.items = items;
    }
    Ok(())
}

fn outline(kind: &str, rect: Rect, profile: Profile) -> Result<Vec<Item>, LayoutError> {
    let node_shape = Shape::plain(ShapeStyle::Node);
    let rule_shape = Shape::plain(ShapeStyle::Rule);
    let right = rect.x.checked_add(rect.w).ok_or(LayoutError::Overflow)?;
    let bottom = rect.y.checked_add(rect.h).ok_or(LayoutError::Overflow)?;
    let cx = rect.x + rect.w / 2;
    let cy = rect.y + rect.h / 2;
    let inset = (rect.h / 2).min(rect.w / 4);
    let poly = |points: Vec<Point>| {
        vec![Item::Polygon(PolygonItem {
            shape: node_shape,
            points,
        })]
    };
    let pt = |x, y| Point { x, y };
    match kind {
        "rounded" => {
            let r = layout_const(profile, "corner_radius")?;
            Ok(vec![Item::RoundRect(RoundRectItem {
                shape: node_shape,
                rect,
                r,
            })])
        }
        "stadium" => {
            let r = if profile == Profile::Vector {
                rect.w.min(rect.h) / 2
            } else {
                0
            };
            Ok(vec![Item::RoundRect(RoundRectItem {
                shape: node_shape,
                rect,
                r,
            })])
        }
        "subroutine" => subroutine_outline(rect, right, bottom, profile),
        "cylinder" | "lin-cyl" => Ok(cylinder_outline(
            rect,
            right,
            bottom,
            profile,
            kind == "lin-cyl",
        )),
        "diamond" => Ok(poly(vec![
            pt(cx, rect.y),
            pt(right, cy),
            pt(cx, bottom),
            pt(rect.x, cy),
        ])),
        "circle" | "ellipse" => Ok(vec![Item::Ellipse(EllipseItem {
            shape: node_shape,
            cx,
            cy,
            rx: rect.w / 2,
            ry: rect.h / 2,
        })]),
        "doublecircle" => {
            if profile == Profile::Cell {
                Ok(vec![Item::Rect(RectItem {
                    shape: Shape::plain(ShapeStyle::Node).with_line(Line::Double),
                    rect,
                })])
            } else {
                let rx = rect.w / 2;
                let ry = rect.h / 2;
                Ok(vec![
                    Item::Ellipse(EllipseItem {
                        shape: node_shape,
                        cx,
                        cy,
                        rx,
                        ry,
                    }),
                    Item::Ellipse(EllipseItem {
                        shape: rule_shape,
                        cx,
                        cy,
                        rx: (rx - 256).max(1),
                        ry: (ry - 256).max(1),
                    }),
                ])
            }
        }
        "hexagon" => Ok(poly(vec![
            pt(rect.x + inset, rect.y),
            pt(right - inset, rect.y),
            pt(right, cy),
            pt(right - inset, bottom),
            pt(rect.x + inset, bottom),
            pt(rect.x, cy),
        ])),
        "lean-r" => Ok(poly(vec![
            pt(rect.x + inset, rect.y),
            pt(right, rect.y),
            pt(right - inset, bottom),
            pt(rect.x, bottom),
        ])),
        "lean-l" => Ok(poly(vec![
            pt(rect.x, rect.y),
            pt(right - inset, rect.y),
            pt(right, bottom),
            pt(rect.x + inset, bottom),
        ])),
        "trap-b" => Ok(poly(vec![
            pt(rect.x + inset, rect.y),
            pt(right - inset, rect.y),
            pt(right, bottom),
            pt(rect.x, bottom),
        ])),
        "trap-t" => Ok(poly(vec![
            pt(rect.x, rect.y),
            pt(right, rect.y),
            pt(right - inset, bottom),
            pt(rect.x + inset, bottom),
        ])),
        "odd" => Ok(poly(vec![
            pt(rect.x, rect.y),
            pt(right, rect.y),
            pt(right, bottom),
            pt(rect.x, bottom),
            pt(rect.x + inset, cy),
        ])),
        "doc" => document_outline(rect, right, bottom, false),
        "lin-doc" => document_outline(rect, right, bottom, true),
        _ => Ok(vec![Item::Rect(RectItem {
            shape: node_shape,
            rect,
        })]),
    }
}

fn subroutine_outline(
    rect: Rect,
    right: i32,
    bottom: i32,
    profile: Profile,
) -> Result<Vec<Item>, LayoutError> {
    let node_shape = Shape::plain(ShapeStyle::Node);
    let rule_shape = Shape::plain(ShapeStyle::Rule);
    if profile == Profile::Cell {
        let inset = 1.min(rect.w / 3);
        let bot = rect.y.max(bottom - 1);
        let left_x = rect.x + inset;
        let right_x = left_x.max(right - 1 - inset);
        return Ok(vec![
            Item::Rect(RectItem {
                shape: node_shape,
                rect,
            }),
            Item::Polyline(PolylineItem {
                shape: rule_shape,
                points: vec![
                    Point {
                        x: left_x,
                        y: rect.y,
                    },
                    Point { x: left_x, y: bot },
                ],
                corner: 0,
            }),
            Item::Polyline(PolylineItem {
                shape: rule_shape,
                points: vec![
                    Point {
                        x: right_x,
                        y: rect.y,
                    },
                    Point { x: right_x, y: bot },
                ],
                corner: 0,
            }),
        ]);
    }
    let pad_x = layout_const(profile, "node_pad_x")?;
    let inset = pad_x.min(rect.w / 3);
    Ok(vec![
        Item::Rect(RectItem {
            shape: node_shape,
            rect,
        }),
        Item::Polyline(PolylineItem {
            shape: rule_shape,
            points: vec![
                Point {
                    x: rect.x + inset,
                    y: rect.y,
                },
                Point {
                    x: rect.x + inset,
                    y: bottom,
                },
            ],
            corner: 0,
        }),
        Item::Polyline(PolylineItem {
            shape: rule_shape,
            points: vec![
                Point {
                    x: right - inset,
                    y: rect.y,
                },
                Point {
                    x: right - inset,
                    y: bottom,
                },
            ],
            corner: 0,
        }),
    ])
}

fn cylinder_outline(rect: Rect, right: i32, bottom: i32, profile: Profile, lined: bool) -> Vec<Item> {
    let node_shape = Shape::plain(ShapeStyle::Node);
    let rule_shape = Shape::plain(ShapeStyle::Rule);
    if profile == Profile::Cell {
        return vec![Item::RoundRect(RoundRectItem {
            shape: node_shape,
            rect,
            r: 0,
        })];
    }
    let rx = rect.w / 2;
    let cx = rect.x + rx;
    let ry = 384.min(rect.h / 4);
    let top_y = rect.y + ry;
    let bot_y = bottom - ry;
    let dx = i32::try_from(floor_div(i64::from(rx) * 18097, 32768)).unwrap_or(0);
    let dy = i32::try_from(floor_div(i64::from(ry) * 18097, 32768)).unwrap_or(0);
    let pt = |x, y| Point { x, y };
    let rim = |y: i32| {
        Item::Path(PathItem {
            shape: rule_shape,
            commands: vec![
                PathCommand::Move(pt(rect.x, y)),
                PathCommand::Curve {
                    c1: pt(rect.x, y + dy),
                    c2: pt(cx - dx, y + ry),
                    to: pt(cx, y + ry),
                },
                PathCommand::Curve {
                    c1: pt(cx + dx, y + ry),
                    c2: pt(right, y + dy),
                    to: pt(right, y),
                },
            ],
        })
    };
    let mut items = vec![
        Item::Path(PathItem {
            shape: node_shape,
            commands: vec![
                PathCommand::Move(pt(rect.x, top_y)),
                PathCommand::Curve {
                    c1: pt(rect.x, top_y - dy),
                    c2: pt(cx - dx, rect.y),
                    to: pt(cx, rect.y),
                },
                PathCommand::Curve {
                    c1: pt(cx + dx, rect.y),
                    c2: pt(right, top_y - dy),
                    to: pt(right, top_y),
                },
                PathCommand::Line(pt(right, bot_y)),
                PathCommand::Curve {
                    c1: pt(right, bot_y + dy),
                    c2: pt(cx + dx, bottom),
                    to: pt(cx, bottom),
                },
                PathCommand::Curve {
                    c1: pt(cx - dx, bottom),
                    c2: pt(rect.x, bot_y + dy),
                    to: pt(rect.x, bot_y),
                },
                PathCommand::Close,
            ],
        }),
        rim(top_y),
    ];
    if lined {
        items.push(rim(top_y + ry / 2));
    }
    items
}

fn document_outline(
    rect: Rect,
    right: i32,
    bottom: i32,
    lined: bool,
) -> Result<Vec<Item>, LayoutError> {
    let amplitude = rect.h / 8;
    let baseline = bottom - amplitude;
    let mut points = Vec::with_capacity(36);
    points.push(Point {
        x: rect.x,
        y: rect.y,
    });
    points.push(Point {
        x: rect.x,
        y: baseline,
    });
    for index in 0..33_i64 {
        let x = checked_i32(i64::from(rect.x) + floor_div(i64::from(rect.w) * index, 32))?;
        let angle = checked_i32(index * 2048)?;
        let y = checked_i32(
            i64::from(baseline) + floor_div(i64::from(amplitude) * i64::from(sin_q15(angle)), 32768),
        )?;
        points.push(Point { x, y });
    }
    points.push(Point {
        x: right,
        y: rect.y,
    });
    let mut items = vec![Item::Polygon(PolygonItem {
        shape: Shape::plain(ShapeStyle::Node),
        points,
    })];
    if lined {
        let line_x = rect.x + rect.w / 22;
        items.push(Item::Polyline(PolylineItem {
            shape: Shape::plain(ShapeStyle::Rule),
            points: vec![
                Point {
                    x: line_x,
                    y: rect.y,
                },
                Point {
                    x: line_x,
                    y: baseline,
                },
            ],
            corner: 0,
        }));
    }
    Ok(items)
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used)]
mod tests {
    use crate::{
        cells::{self, Options as CellOptions},
        layout::{families::layout, flowchart::from_flowchart},
        model,
        scene::{DumpOptions, GroupRole, Item, Profile},
        syntax,
    };

    #[test]
    fn selected_flowchart_shapes_and_aliases_match_across_profiles() {
        let shorthand = "flowchart LR\n  A(Start) --> B{Valid?} --> C[(Store)] --> D((End))\n  E([Pill]) --> F[[Sub]] --> G{{Prep}} --> H(((Stop)))\n";
        let explicit = "flowchart LR\n  A@{ shape: rounded, label: \"Start\" } --> B@{ shape: diam, label: \"Valid?\" } --> C@{ shape: cyl, label: \"Store\" } --> D@{ shape: circle, label: \"End\" }\n  E@{ shape: stadium, label: \"Pill\" } --> F@{ shape: fr-rect, label: \"Sub\" } --> G@{ shape: hex, label: \"Prep\" } --> H@{ shape: dbl-circ, label: \"Stop\" }\n";
        for profile in [Profile::Vector, Profile::Cell] {
            let pa = syntax::flowchart::parse(shorthand, &[]);
            let (ma, _) = model::flowchart::resolve(shorthand, &pa.document);
            let sa = layout(&from_flowchart(&ma, profile, DumpOptions::default())).unwrap().0;

            let pb = syntax::flowchart::parse(explicit, &[]);
            let (mb, _) = model::flowchart::resolve(explicit, &pb.document);
            let sb = layout(&from_flowchart(&mb, profile, DumpOptions::default())).unwrap().0;

            assert_eq!(sa.dump(), sb.dump());
            assert_eq!(sa.items(), sb.items());
            if profile == Profile::Vector {
                let group = |id: &str| sa.items().iter().find(|g| g.owner == id).unwrap();
                assert!(matches!(group("A").items[0], Item::RoundRect(_)));
                assert!(matches!(&group("B").items[0], Item::Polygon(p) if p.points.len() == 4));
                assert!(matches!(group("C").items[0], Item::Path(_)));
                assert!(matches!(&group("D").items[0], Item::Ellipse(e) if e.rx == e.ry));
            } else {
                let rendered = cells::render(&sa, &CellOptions::default()).unwrap();
                assert_eq!(rendered.refused_clusters, 0, "{}", rendered.text);
            }
        }
    }

    #[test]
    fn flowchart_perimeter_contacts_hold_in_lr_and_tb_with_returns() {
        for dir in ["LR", "TB"] {
            let src = format!(
                "flowchart {dir}\n  A(Start verification pipeline) --> B{{Is incoming payload valid and signed?}}\n  B -->|yes| C[(Primary event store)] --> D((Completed))\n  C -->|retry| B\n  D -->|audit| C\n"
            );
            let parsed = syntax::flowchart::parse(&src, &[]);
            let (resolved, _) = model::flowchart::resolve(&src, &parsed.document);
            let sc = layout(&from_flowchart(&resolved, Profile::Vector, DumpOptions::default()))
                .unwrap()
                .0;
            assert!(sc.check().unwrap());
            for (group, route) in sc
                .items()
                .iter()
                .filter(|g| g.role == GroupRole::Edge)
                .zip(sc.routes())
            {
                let wire = group
                    .items
                    .iter()
                    .find_map(|it| match it {
                        Item::Polyline(p) => Some(p),
                        _ => None,
                    })
                    .unwrap();
                let marker = group
                    .items
                    .iter()
                    .find_map(|it| match it {
                        Item::MarkerRef(m) => Some(m),
                        _ => None,
                    })
                    .unwrap();
                assert_eq!(wire.points.last().copied(), Some(marker.at), "{dir} {}", route.id);
            }
        }
    }
}
