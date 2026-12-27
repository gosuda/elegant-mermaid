use crate::{
    geom::{Point, Rect, Size},
    layout::{
        input::{Input, Label, Route},
        layered::LayoutError,
    },
    measure,
    scene::{
        Align, BoxRole, Group, GroupRole, Item, Profile, Run, SceneBox, SceneLabel, SceneRoute,
        TextItem, TextRole, TextStyle,
    },
};

pub(super) fn is_mult_label(routes: &[Route], label: &Label) -> Option<(usize, bool)> {
    for (idx, r) in routes.iter().enumerate() {
        if label.owner != r.id {
            continue;
        }
        if label.id.strip_prefix(&r.id) == Some(".start") {
            return Some((idx, true));
        }
        if label.id.strip_prefix(&r.id) == Some(".end") {
            return Some((idx, false));
        }
    }
    None
}

pub(super) fn route_has_mult(labels: &[Label], route_id: &str) -> bool {
    labels.iter().any(|l| {
        l.owner == route_id && matches!(l.id.strip_prefix(route_id), Some(".start") | Some(".end"))
    })
}

pub(super) fn has_any_mult(input: &Input) -> bool {
    input
        .labels
        .iter()
        .any(|l| is_mult_label(&input.routes, l).is_some())
}

fn scene_marker_name(name: &str) -> &str {
    if name == "none" { "" } else { name }
}

fn line_h(profile: Profile) -> Result<i64, LayoutError> {
    let key = format!("{}.line_h", profile.as_str());
    crate::r#gen::layoutconst::LAYOUT_CONST
        .iter()
        .find(|row| row.name == key)
        .map(|row| i64::from(row.value))
        .ok_or(LayoutError::Domain)
}

pub(super) fn place_multiplicities(
    input: &Input,
    canvas: Size,
    boxes: &[SceneBox],
    routes: &[SceneRoute],
    labels: &mut Vec<SceneLabel>,
    groups: &mut [Group],
) -> Result<Size, LayoutError> {
    if !has_any_mult(input) {
        return Ok(canvas);
    }
    let profile = input.profile;
    let base_metric = if profile == Profile::Cell {
        measure::Metric::cell()
    } else {
        measure::Metric::for_role(measure::Role::Label)
    };
    let metric = crate::scene::configured_metric(base_metric, &input.options.config);
    let lh = line_h(profile)?;
    let pad = if profile == Profile::Cell {
        1_i64
    } else {
        256_i64
    };
    let base_canvas = canvas;
    let mut cw = i64::from(canvas.w);
    let mut ch = i64::from(canvas.h);

    for l in &input.labels {
        let Some((r_idx, is_start)) = is_mult_label(&input.routes, l) else {
            continue;
        };
        if l.text.trim().is_empty() {
            continue;
        }
        let measured =
            measure::styled_lines(&l.text, i32::MAX, metric).map_err(|_| LayoutError::Overflow)?;
        if measured.is_empty() {
            continue;
        }
        let tw = measured
            .iter()
            .map(|ml| i64::from(ml.width))
            .max()
            .unwrap_or(0);
        let count = i64::try_from(measured.len().max(1)).map_err(|_| LayoutError::Overflow)?;
        let th = count.checked_mul(lh).ok_or(LayoutError::Overflow)?;
        let line_texts: Vec<String> = measured.iter().map(|ml| ml.text.clone()).collect();
        let runs: Vec<Vec<Run>> = measured
            .iter()
            .map(|ml| {
                ml.runs
                    .iter()
                    .map(|r| Run {
                        text: r.text.to_string(),
                        bold: r.bold,
                        italic: r.italic,
                    })
                    .collect()
            })
            .collect();

        let Some(model_route) = input.routes.get(r_idx) else {
            continue;
        };
        let Some(placed_route) = routes.iter().find(|r| r.id == model_route.id) else {
            continue;
        };
        let Some((&first_pt, rest)) = placed_route.points.split_first() else {
            continue;
        };
        let Some((&last_pt, middle)) = rest.split_last() else {
            continue;
        };
        let second_pt = rest.first().copied().unwrap_or(last_pt);
        let prev_pt = middle.last().copied().unwrap_or(first_pt);
        let (tip, adj, marker) = if is_start {
            (
                first_pt,
                second_pt,
                scene_marker_name(&model_route.marker_start),
            )
        } else {
            (last_pt, prev_pt, scene_marker_name(&model_route.marker_end))
        };

        let chosen = choose_rect(
            profile,
            base_canvas,
            boxes,
            routes,
            labels,
            tip,
            adj,
            marker,
            tw,
            th,
            pad,
        )?;
        cw = cw.max(i64::from(chosen.x) + i64::from(chosen.w) + pad);
        ch = ch.max(i64::from(chosen.y) + i64::from(chosen.h) + pad);
        labels.push(SceneLabel {
            id: l.id.clone(),
            owner: l.owner.clone(),
            text: l.text.clone(),
            rect: chosen,
            lines: line_texts,
        });
        if let Some(group) = groups
            .iter_mut()
            .find(|g| g.role == GroupRole::Edge && g.owner == model_route.id)
        {
            group.items.push(Item::Text(TextItem {
                rect: chosen,
                role: TextRole::Label,
                size: 14,
                align: Align::Middle,
                style: TextStyle::Text,
                series: 0,
                lines: runs,
            }));
        }
    }
    Ok(Size {
        w: i32::try_from(cw).map_err(|_| LayoutError::Overflow)?,
        h: i32::try_from(ch).map_err(|_| LayoutError::Overflow)?,
    })
}

fn candidates(
    profile: Profile,
    tip: Point,
    adj: Point,
    marker: &str,
    tw: i64,
    th: i64,
    band: i64,
) -> Vec<(i64, i64)> {
    let (tx, ty) = (i64::from(tip.x), i64::from(tip.y));
    let (ax, ay) = (i64::from(adj.x), i64::from(adj.y));
    let has_marker = !marker.is_empty();
    let mut out = Vec::with_capacity(16);
    if profile == Profile::Vector {
        let first_step = 4 * band;
        let base_along = if !has_marker {
            256
        } else if marker == "lollipop" {
            896
        } else {
            640
        };
        let step_along = 512;
        if ay == ty {
            let rightward = ax >= tx;
            for i in 0..4_i64 {
                let off = base_along + (first_step + i) * step_along;
                let x = if rightward { tx + off } else { tx - off - tw };
                out.extend([
                    (x, ty - 256 - th),
                    (x, ty + 256),
                    (x, ty - 512 - th),
                    (x, ty + 512),
                ]);
            }
        } else {
            let downward = ay >= ty;
            for i in 0..4_i64 {
                let off = base_along + (first_step + i) * step_along;
                let y = if downward { ty + off } else { ty - off - th };
                out.extend([
                    (tx + 256, y),
                    (tx - 256 - tw, y),
                    (tx + 512, y),
                    (tx - 512 - tw, y),
                ]);
            }
        }
        return out;
    }

    let d = 1 + 2 * band;
    for i in 0..4_i64 {
        let off = i64::from(has_marker) + i;
        if ay == ty {
            let x = if ax >= tx { tx + off } else { tx - off - tw };
            out.extend([
                (x, ty + 1 - d - th),
                (x, ty + d),
                (x, ty - d - th),
                (x, ty + d + 1),
            ]);
        } else {
            let y = if ay >= ty { ty + off } else { ty - off - th };
            out.extend([
                (tx + d, y),
                (tx - d - tw, y),
                (tx + d + 1, y),
                (tx - d - 1 - tw, y),
            ]);
        }
    }
    out
}

fn hard_ok(
    boxes: &[SceneBox],
    labels: &[SceneLabel],
    x: i64,
    y: i64,
    w: i64,
    h: i64,
    pad: i64,
) -> bool {
    let max_i32 = i64::from(i32::MAX);
    if x < 0 || y < 0 || w < 0 || h < 0 || x + w > max_i32 || y + h > max_i32 {
        return false;
    }
    for b in boxes {
        let (bx, by, bw, bh) = (
            i64::from(b.rect.x),
            i64::from(b.rect.y),
            i64::from(b.rect.w),
            i64::from(b.rect.h),
        );
        let disjoint = x + w <= bx || bx + bw <= x || y + h <= by || by + bh <= y;
        if b.exclusive && !disjoint {
            return false;
        }
        if b.role == BoxRole::Group && !disjoint {
            let strict_inside = bx < x && x + w < bx + bw && by < y && y + h < by + bh;
            if !strict_inside {
                return false;
            }
        }
    }
    for l in labels {
        if l.rect.w <= 0 || l.rect.h <= 0 {
            continue;
        }
        if label_collision(l, x, y, w, h, pad) {
            return false;
        }
    }
    true
}

fn label_collision(l: &SceneLabel, x: i64, y: i64, w: i64, h: i64, pad: i64) -> bool {
    let (lx, ly, lw, lh) = (
        i64::from(l.rect.x),
        i64::from(l.rect.y),
        i64::from(l.rect.w),
        i64::from(l.rect.h),
    );
    !(x + w + pad <= lx || lx + lw + pad <= x || y + h <= ly || ly + lh <= y)
}

fn wire_ok(profile: Profile, routes: &[SceneRoute], x: i64, y: i64, w: i64, h: i64) -> bool {
    if w <= 0 || h <= 0 {
        return true;
    }
    let (x1, y1) = if profile == Profile::Cell {
        (x + w - 1, y + h - 1)
    } else {
        (x + w, y + h)
    };
    for rt in routes {
        for seg in rt.points.windows(2) {
            let (Some(a), Some(b)) = (seg.first(), seg.get(1)) else {
                continue;
            };
            let (sx0, sx1) = (i64::from(a.x.min(b.x)), i64::from(a.x.max(b.x)));
            let (sy0, sy1) = (i64::from(a.y.min(b.y)), i64::from(a.y.max(b.y)));
            if !(sx1 < x || x1 < sx0 || sy1 < y || y1 < sy0) {
                return false;
            }
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn choose_rect(
    profile: Profile,
    canvas: Size,
    boxes: &[SceneBox],
    routes: &[SceneRoute],
    labels: &[SceneLabel],
    tip: Point,
    adj: Point,
    marker: &str,
    tw: i64,
    th: i64,
    pad: i64,
) -> Result<Rect, LayoutError> {
    let to_rect = |x: i64, y: i64| -> Result<Rect, LayoutError> {
        Ok(Rect {
            x: i32::try_from(x).map_err(|_| LayoutError::Overflow)?,
            y: i32::try_from(y).map_err(|_| LayoutError::Overflow)?,
            w: i32::try_from(tw).map_err(|_| LayoutError::Overflow)?,
            h: i32::try_from(th).map_err(|_| LayoutError::Overflow)?,
        })
    };
    for band in 0..4 {
        for (x, y) in candidates(profile, tip, adj, marker, tw, th, band) {
            if hard_ok(boxes, labels, x, y, tw, th, pad) && wire_ok(profile, routes, x, y, tw, th) {
                return to_rect(x, y);
            }
        }
    }
    let max_right = boxes.iter().fold(i64::from(canvas.w), |m, b| {
        m.max(i64::from(b.rect.x) + i64::from(b.rect.w))
    });
    let fx = max_right + pad;
    let mut fy = i64::from(tip.y).max(0);
    for _ in 0..=labels.len() {
        if hard_ok(boxes, labels, fx, fy, tw, th, pad) {
            return to_rect(fx, fy);
        }
        let next = labels
            .iter()
            .filter(|l| l.rect.w > 0 && l.rect.h > 0 && label_collision(l, fx, fy, tw, th, pad))
            .map(|l| i64::from(l.rect.y) + i64::from(l.rect.h))
            .filter(|&bottom| bottom > fy)
            .max();
        let Some(bottom) = next else {
            break;
        };
        fy = bottom;
    }
    Err(LayoutError::Overflow)
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;
    use crate::{
        cells::{self, Options as CellOptions},
        layout::class::{from_class, layout},
        scene::DumpOptions,
    };
    use std::collections::HashMap;

    fn dist(a: Rect, b: Rect) -> f64 {
        let acx = f64::from(a.x) + f64::from(a.w) / 2.0;
        let acy = f64::from(a.y) + f64::from(a.h) / 2.0;
        let bcx = f64::from(b.x) + f64::from(b.w) / 2.0;
        let bcy = f64::from(b.y) + f64::from(b.h) / 2.0;
        (acx - bcx).hypot(acy - bcy)
    }

    #[test]
    fn fallback_multiplicities_reuse_the_original_gutter() {
        let long = "abcdefghijklmnopqrstuvwxyzabcdefghijklmnopqrstuvwxyz";
        let src = format!(
            "classDiagram\nnamespace N {{\n  class A\n  class B\n  class C\n}}\nA \"{long}\" --> B\nB \"{long}\" --> C\n"
        );
        let parsed = crate::syntax::class::parse(&src, &[]);
        assert!(parsed.diagnostics.is_empty());
        let (model, diags) = crate::model::class::resolve(&src, &parsed.document);
        assert!(diags.is_empty());
        let input = from_class(&model, Profile::Cell, DumpOptions::default()).unwrap();
        let (scene, _) = layout(&input).unwrap();
        let first = scene.labels().iter().find(|l| l.id == "e0.start").unwrap();
        let second = scene.labels().iter().find(|l| l.id == "e1.start").unwrap();
        assert_eq!(first.rect.x, second.rect.x);
        assert!(second.rect.y >= first.rect.y + first.rect.h);
    }

    #[test]
    fn gutter_multiplicities_skip_tall_labels() {
        let labels = vec![SceneLabel {
            id: "tall".to_owned(),
            owner: "e0".to_owned(),
            text: "tall".to_owned(),
            rect: Rect {
                x: 21,
                y: 10,
                w: 10,
                h: 8,
            },
            lines: Vec::new(),
        }];
        let chosen = choose_rect(
            Profile::Cell,
            Size { w: 20, h: 40 },
            &[],
            &[],
            &labels,
            Point { x: 0, y: 10 },
            Point { x: -1, y: 10 },
            "",
            2,
            1,
            1,
        )
        .unwrap();
        assert_eq!(
            chosen,
            Rect {
                x: 21,
                y: 18,
                w: 2,
                h: 1,
            }
        );
    }

    #[test]
    fn class_multiplicities_stay_near_authored_endpoints() {
        let src = "classDiagram\n  direction LR\n  Account \"1\" --> \"0..*\" Invoice : owns\n";
        let parsed = crate::syntax::class::parse(src, &[]);
        assert!(parsed.diagnostics.is_empty());
        let (model, diags) = crate::model::class::resolve(src, &parsed.document);
        assert!(diags.is_empty());
        for profile in [Profile::Vector, Profile::Cell] {
            let input = from_class(&model, profile, DumpOptions::default()).unwrap();
            let (scene, _) = layout(&input).unwrap();
            assert!(scene.check().is_ok());

            let boxes: HashMap<_, _> = scene
                .boxes()
                .iter()
                .map(|b| (b.id.as_str(), b.rect))
                .collect();
            let labels: HashMap<_, _> = scene
                .labels()
                .iter()
                .map(|l| (l.text.as_str(), l.rect))
                .collect();
            assert!(labels.contains_key("owns"));
            assert!(labels.contains_key("1"));
            assert!(labels.contains_key("0..*"));

            assert!(dist(labels["1"], boxes["Account"]) < dist(labels["1"], boxes["Invoice"]));
            assert!(
                dist(labels["0..*"], boxes["Invoice"]) < dist(labels["0..*"], boxes["Account"])
            );

            if profile == Profile::Cell {
                let out = cells::render(&scene, &CellOptions::default()).unwrap();
                assert_eq!(out.refused_clusters, 0);
                assert!(out.text.contains("owns"));
                assert!(out.text.contains("0..*"));
            }
        }
    }

    fn segment_misses_label(rect: Rect, segment: &[Point]) -> bool {
        let (a, b) = (segment[0], segment[1]);
        a.x.max(b.x) < rect.x
            || a.x.min(b.x) > rect.x + rect.w
            || a.y.max(b.y) < rect.y
            || a.y.min(b.y) > rect.y + rect.h
    }

    #[test]
    fn advanced_multiplicity_labels_clear_routes() {
        let src = "classDiagram\n  class A\n  class B\n  class C\n  class D\n  class Client\n  class IService\n  class Impl\n\n  A *--o B\n  A o--* C\n  A o--o D\n  A *--* C\n  Client --() IService\n  IService ()-- Impl\n\n  A \"1\" -- \"many\" B\n  A \"0..1\" ..> \"1\" C\n\n  Client ..|> IService\n";
        let parsed = crate::syntax::class::parse(src, &[]);
        assert!(parsed.diagnostics.is_empty());
        let (model, diags) = crate::model::class::resolve(src, &parsed.document);
        assert!(diags.is_empty());
        let cell = from_class(&model, Profile::Cell, DumpOptions::default()).unwrap();
        let (scene, _) = layout(&cell).unwrap();
        let out = cells::render(&scene, &CellOptions::default()).unwrap();
        assert_eq!(out.refused_clusters, 0);
        assert!(out.text.contains("many"));
        assert!(out.text.contains("0..1"));
        let input = from_class(&model, Profile::Vector, DumpOptions::default()).unwrap();
        let (scene, _) = layout(&input).unwrap();
        assert!(scene.check().is_ok());
        assert_eq!(scene.routes().len(), 9);
        let mults: Vec<_> = scene
            .labels()
            .iter()
            .filter(|l| l.id.ends_with(".start") || l.id.ends_with(".end"))
            .collect();
        let mut texts: Vec<_> = mults.iter().map(|l| l.text.as_str()).collect();
        texts.sort_unstable();
        assert_eq!(texts, ["0..1", "1", "1", "many"]);
        for label in mults {
            for route in scene.routes() {
                assert!(
                    route
                        .points
                        .windows(2)
                        .all(|segment| segment_misses_label(label.rect, segment)),
                    "label {} crosses route {}",
                    label.id,
                    route.id
                );
            }
        }
    }
}
