use std::collections::BTreeMap;

use super::{input::Input, layered::LayoutError};
use crate::geom::{Point, Rect, floor_div, sin_q15};
use crate::scene::{BoxRole, Group, GroupRole, Item, Profile, Scene, ShapeStyle};

#[derive(Clone, Copy, PartialEq, Eq)]
enum PortKind {
    Diamond,
    Ellipse,
    Cylinder,
    Stadium,
    Hexagon,
    LeanRight,
    LeanLeft,
    TrapBottom,
    TrapTop,
    Odd,
    Document,
}

#[derive(Clone, Copy)]
struct Outline {
    rect: Rect,
    kind: PortKind,
}

fn port_kind_of(raw: &str) -> Option<PortKind> {
    let shape = raw.split_once(':').map_or(raw, |(id, _)| id);
    match shape {
        "choice" | "diamond" | "diam" | "bpmn-gateway" => Some(PortKind::Diamond),
        "sm-circ" | "fr-circ" | "usecaseEllipse" | "usecaseBusiness" | "circle" | "f-circ"
        | "cross-circ" | "iconCircle" | "doublecircle" | "dbl-circ" | "bpmn-start" | "bpmn-end"
        | "bpmn-intermediate" | "bpmn-boundary" | "ellipse" => Some(PortKind::Ellipse),
        "cylinder" | "cyl" | "h-cyl" | "lin-cyl" | "bpmn-data-store" => Some(PortKind::Cylinder),
        "stadium" => Some(PortKind::Stadium),
        "hexagon" | "hex" => Some(PortKind::Hexagon),
        "lean_right" | "lean-r" => Some(PortKind::LeanRight),
        "lean_left" | "lean-l" => Some(PortKind::LeanLeft),
        "trapezoid" | "trap-b" => Some(PortKind::TrapBottom),
        "inv_trapezoid" | "trap-t" => Some(PortKind::TrapTop),
        "odd" => Some(PortKind::Odd),
        "doc" | "lin-doc" => Some(PortKind::Document),
        _ => None,
    }
}

pub(super) fn apply(input: &Input, scene: &Scene, groups: &mut [Group]) -> Result<(), LayoutError> {
    if input.profile != Profile::Vector {
        return Ok(());
    }
    let mut outlines = BTreeMap::new();
    for (node, placed) in input.boxes.iter().zip(scene.boxes()) {
        if node.role != BoxRole::Node {
            continue;
        }
        if let Some(kind) = port_kind_of(&node.shape) {
            outlines.insert(
                node.id.as_str(),
                Outline {
                    rect: placed.rect,
                    kind,
                },
            );
        }
    }
    if outlines.is_empty() {
        return Ok(());
    }
    let edges = groups.iter_mut().filter(|g| g.role == GroupRole::Edge);
    for ((group, route), model) in edges.zip(scene.routes()).zip(&input.routes) {
        let Some((&first_pt, rest)) = route.points.split_first() else {
            continue;
        };
        let Some((&last_pt, middle)) = rest.split_last() else {
            continue;
        };
        let second_pt = rest.first().copied().unwrap_or(last_pt);
        let prev_pt = middle.last().copied().unwrap_or(first_pt);
        let start = contact(outlines.get(route.from.as_str()), first_pt, second_pt)?;
        let end = contact(outlines.get(route.to.as_str()), last_pt, prev_pt)?;
        if start == first_pt && end == last_pt {
            continue;
        }
        let mut first = !matches!(model.marker_start.as_str(), "" | "none");
        for item in &mut group.items {
            match item {
                Item::Polyline(line) if line.shape.style == ShapeStyle::Edge => {
                    if let Some(slot) = line.points.first_mut() {
                        *slot = start;
                    }
                    if let Some(slot) = line.points.last_mut() {
                        *slot = end;
                    }
                }
                Item::MarkerRef(marker) => {
                    marker.at = if first { start } else { end };
                    first = false;
                }
                _ => {}
            }
        }
    }
    Ok(())
}

fn checked_coord(v: i128) -> Result<i32, LayoutError> {
    i32::try_from(v).map_err(|_| LayoutError::Overflow)
}

fn ellipse_reach(r: i128, q: i128, k: i128) -> i128 {
    (r * r * (q * q - k * k) / (q * q)).isqrt()
}

fn contact(outline: Option<&Outline>, point: Point, adjacent: Point) -> Result<Point, LayoutError> {
    let Some(&outline) = outline else {
        return Ok(point);
    };
    let b = outline.rect;
    if b.w < 2 || b.h < 2 {
        return Ok(point);
    }
    match outline.kind {
        PortKind::Diamond | PortKind::Ellipse => outline.symmetric_contact(point, adjacent),
        PortKind::Cylinder => outline.cylinder_contact(point, adjacent),
        PortKind::Stadium => outline.stadium_contact(point, adjacent),
        PortKind::Hexagon => outline.hexagon_contact(point, adjacent),
        PortKind::LeanRight
        | PortKind::LeanLeft
        | PortKind::TrapBottom
        | PortKind::TrapTop
        | PortKind::Odd => outline.slanted_contact(point, adjacent),
        PortKind::Document => outline.document_contact(point, adjacent),
    }
}

fn document_wave_point(rect: Rect, index: i64) -> (i64, i64) {
    let amplitude = i64::from(rect.h / 8);
    let baseline = i64::from(rect.y) + i64::from(rect.h) - amplitude;
    let x = i64::from(rect.x) + floor_div(i64::from(rect.w) * index, 32);
    let y = baseline + floor_div(amplitude * i64::from(sin_q15((index * 2048) as i32)), 32768);
    (x, y)
}

fn slanted_polygon(rect: Rect, kind: PortKind) -> Vec<Point> {
    let inset = (rect.h / 2).min(rect.w / 4);
    let right = rect.x + rect.w;
    let bottom = rect.y + rect.h;
    let cy = rect.y + rect.h / 2;
    match kind {
        PortKind::LeanRight => vec![
            Point {
                x: rect.x + inset,
                y: rect.y,
            },
            Point {
                x: right,
                y: rect.y,
            },
            Point {
                x: right - inset,
                y: bottom,
            },
            Point {
                x: rect.x,
                y: bottom,
            },
        ],
        PortKind::LeanLeft => vec![
            Point {
                x: rect.x,
                y: rect.y,
            },
            Point {
                x: right - inset,
                y: rect.y,
            },
            Point {
                x: right,
                y: bottom,
            },
            Point {
                x: rect.x + inset,
                y: bottom,
            },
        ],
        PortKind::TrapBottom => vec![
            Point {
                x: rect.x + inset,
                y: rect.y,
            },
            Point {
                x: right - inset,
                y: rect.y,
            },
            Point {
                x: right,
                y: bottom,
            },
            Point {
                x: rect.x,
                y: bottom,
            },
        ],
        PortKind::TrapTop => vec![
            Point {
                x: rect.x,
                y: rect.y,
            },
            Point {
                x: right,
                y: rect.y,
            },
            Point {
                x: right - inset,
                y: bottom,
            },
            Point {
                x: rect.x + inset,
                y: bottom,
            },
        ],
        PortKind::Odd => vec![
            Point {
                x: rect.x,
                y: rect.y,
            },
            Point {
                x: right,
                y: rect.y,
            },
            Point {
                x: right,
                y: bottom,
            },
            Point {
                x: rect.x,
                y: bottom,
            },
            Point {
                x: rect.x + inset,
                y: cy,
            },
        ],
        _ => Vec::new(),
    }
}

fn vertical_edge_intersection(a: Point, b: Point, x: i64) -> Option<i64> {
    let (x0, x1) = (i64::from(a.x), i64::from(b.x));
    if x0 == x1 {
        return (x == x0).then(|| i64::from(a.y));
    }
    if x < x0.min(x1) || x > x0.max(x1) {
        return None;
    }
    let (y0, y1) = (i64::from(a.y), i64::from(b.y));
    Some(y0 + floor_div((y1 - y0) * (x - x0), x1 - x0))
}

fn vertical_polygon_contact(
    points: &[Point],
    point: Point,
    top: bool,
) -> Result<Option<Point>, LayoutError> {
    if points.len() < 3 {
        return Ok(None);
    }
    let x = i64::from(point.x);
    let mut best = i64::from(point.y);
    let mut found = false;
    for index in 0..points.len() {
        let a = points[index];
        let b = points[(index + 1) % points.len()];
        let Some(y) = vertical_edge_intersection(a, b, x) else {
            continue;
        };
        if !found || (top && y < best) || (!top && y > best) {
            best = y;
            found = true;
        }
    }
    if !found {
        return Ok(None);
    }
    Ok(Some(Point {
        y: checked_coord(i128::from(best))?,
        ..point
    }))
}

fn stadium_horizontal_contact(
    b: Rect,
    point: Point,
    adjacent: Point,
    r: i128,
    cy: i128,
) -> Result<Option<Point>, LayoutError> {
    if point.y != adjacent.y || point.x == adjacent.x {
        return Ok(None);
    }
    let k = (i128::from(point.y) - cy).abs();
    if k > r {
        return Ok(None);
    }
    let reach = (r * r - k * k).isqrt();
    let x = if point.x == b.x && adjacent.x < point.x {
        i128::from(b.x) + r - reach
    } else if i128::from(point.x) == i128::from(b.x) + i128::from(b.w) && adjacent.x > point.x {
        i128::from(b.x) + i128::from(b.w) - r + reach
    } else {
        return Ok(None);
    };
    Ok(Some(Point {
        x: checked_coord(x)?,
        ..point
    }))
}

fn stadium_vertical_contact(
    b: Rect,
    point: Point,
    adjacent: Point,
    r: i128,
    cy: i128,
) -> Result<Option<Point>, LayoutError> {
    if point.x != adjacent.x || point.y == adjacent.y {
        return Ok(None);
    }
    let left_cx = i128::from(b.x) + r;
    let right_cx = i128::from(b.x) + i128::from(b.w) - r;
    let x = i128::from(point.x);
    if x >= left_cx && x <= right_cx {
        return Ok(None);
    }
    let cx = if x > right_cx { right_cx } else { left_cx };
    let k = (x - cx).abs();
    if k > r {
        return Ok(None);
    }
    let reach = (r * r - k * k).isqrt();
    let y = if point.y == b.y && adjacent.y < point.y {
        cy - reach
    } else if i128::from(point.y) == i128::from(b.y) + i128::from(b.h) && adjacent.y > point.y {
        cy + reach
    } else {
        return Ok(None);
    };
    Ok(Some(Point {
        y: checked_coord(y)?,
        ..point
    }))
}

impl Outline {
    fn document_contact(self, point: Point, adjacent: Point) -> Result<Point, LayoutError> {
        if point.x != adjacent.x || point.y == adjacent.y {
            return Ok(point);
        }
        let rect = self.rect;
        let bottom = i64::from(rect.y) + i64::from(rect.h);
        if i64::from(point.y) != bottom || adjacent.y <= point.y {
            return Ok(point);
        }
        let x64 = i64::from(point.x);
        let (mut x0, mut y0) = document_wave_point(rect, 0);
        let mut chosen = y0;
        for index in 1..=32_i64 {
            let (x1, y1) = document_wave_point(rect, index);
            if x64 > x1 {
                x0 = x1;
                y0 = y1;
                continue;
            }
            chosen = if x1 == x0 {
                y1
            } else {
                y0 + floor_div((y1 - y0) * (x64 - x0), x1 - x0)
            };
            break;
        }
        Ok(Point {
            y: checked_coord(i128::from(chosen))?,
            ..point
        })
    }
}

fn vertical_stadium_horizontal_contact(
    b: Rect,
    point: Point,
    adjacent: Point,
    r: i128,
    cx: i128,
    top_cy: i128,
    bottom_cy: i128,
) -> Result<Option<Point>, LayoutError> {
    if point.y != adjacent.y || point.x == adjacent.x {
        return Ok(None);
    }
    let y = i128::from(point.y);
    let cy = if y < top_cy {
        top_cy
    } else if y > bottom_cy {
        bottom_cy
    } else {
        return Ok(None);
    };
    let k = (y - cy).abs();
    if k > r {
        return Ok(None);
    }
    let reach = (r * r - k * k).isqrt();
    let x = if point.x == b.x && adjacent.x < point.x {
        cx - reach
    } else if i128::from(point.x) == i128::from(b.x) + i128::from(b.w) && adjacent.x > point.x {
        cx + reach
    } else {
        return Ok(None);
    };
    Ok(Some(Point {
        x: checked_coord(x)?,
        ..point
    }))
}

fn vertical_stadium_vertical_contact(
    b: Rect,
    point: Point,
    adjacent: Point,
    r: i128,
    cx: i128,
    top_cy: i128,
    bottom_cy: i128,
) -> Result<Option<Point>, LayoutError> {
    if point.x != adjacent.x || point.y == adjacent.y {
        return Ok(None);
    }
    let k = (i128::from(point.x) - cx).abs();
    if k > r {
        return Ok(None);
    }
    let reach = (r * r - k * k).isqrt();
    let y = if point.y == b.y && adjacent.y < point.y {
        top_cy - reach
    } else if i128::from(point.y) == i128::from(b.y) + i128::from(b.h) && adjacent.y > point.y {
        bottom_cy + reach
    } else {
        return Ok(None);
    };
    Ok(Some(Point {
        y: checked_coord(y)?,
        ..point
    }))
}

impl Outline {
    fn symmetric_contact(self, point: Point, adjacent: Point) -> Result<Point, LayoutError> {
        let b = self.rect;
        if point.y == adjacent.y && point.x != adjacent.x {
            return Ok(Point {
                x: self.along(point, adjacent.x)?,
                ..point
            });
        }
        if point.x != adjacent.x || point.y == adjacent.y {
            return Ok(point);
        }
        let transposed = Self {
            rect: Rect {
                x: b.y,
                y: b.x,
                w: b.h,
                h: b.w,
            },
            ..self
        };
        let y = transposed.along(
            Point {
                x: point.y,
                y: point.x,
            },
            adjacent.y,
        )?;
        Ok(Point { y, ..point })
    }

    fn along(self, point: Point, neighbour: i32) -> Result<i32, LayoutError> {
        let b = self.rect;
        let lo = i128::from(b.x);
        let r = i128::from(b.w / 2);
        let q = i128::from(b.h / 2);
        if r <= 0 || q <= 0 {
            return Ok(point.x);
        }
        let sign = if point.x == b.x && neighbour < point.x {
            -1
        } else if i128::from(point.x) == lo + i128::from(b.w) && neighbour > point.x {
            1
        } else {
            return Ok(point.x);
        };
        let k = (i128::from(point.y) - i128::from(b.y) - q).abs();
        if k > q {
            return Ok(point.x);
        }
        let reach = if self.kind == PortKind::Diamond {
            r * (q - k) / q
        } else {
            ellipse_reach(r, q, k)
        };
        checked_coord(lo + r + sign * reach)
    }

    fn cylinder_contact(self, point: Point, adjacent: Point) -> Result<Point, LayoutError> {
        if point.x != adjacent.x || point.y == adjacent.y {
            return Ok(point);
        }
        let b = self.rect;
        let ry = i128::from(384.min(b.h / 4));
        let q = i128::from(b.w / 2);
        if ry <= 0 || q <= 0 {
            return Ok(point);
        }
        let k = (i128::from(point.x) - i128::from(b.x) - q).abs();
        if k > q {
            return Ok(point);
        }
        let reach = ellipse_reach(ry, q, k);
        if point.y == b.y && adjacent.y < point.y {
            Ok(Point {
                y: checked_coord(i128::from(b.y) + ry - reach)?,
                ..point
            })
        } else if i128::from(point.y) == i128::from(b.y) + i128::from(b.h) && adjacent.y > point.y {
            Ok(Point {
                y: checked_coord(i128::from(b.y) + i128::from(b.h) - ry + reach)?,
                ..point
            })
        } else {
            Ok(point)
        }
    }

    fn stadium_contact(self, point: Point, adjacent: Point) -> Result<Point, LayoutError> {
        let b = self.rect;
        let r = i128::from(b.w.min(b.h) / 2);
        if r <= 0 {
            return Ok(point);
        }
        if b.h > b.w {
            let cx = i128::from(b.x) + i128::from(b.w / 2);
            let top_cy = i128::from(b.y) + r;
            let bottom_cy = i128::from(b.y) + i128::from(b.h) - r;
            if let Some(contact) =
                vertical_stadium_horizontal_contact(b, point, adjacent, r, cx, top_cy, bottom_cy)?
            {
                return Ok(contact);
            }
            if let Some(contact) =
                vertical_stadium_vertical_contact(b, point, adjacent, r, cx, top_cy, bottom_cy)?
            {
                return Ok(contact);
            }
            return Ok(point);
        }
        let cy = i128::from(b.y) + i128::from(b.h / 2);
        if let Some(contact) = stadium_horizontal_contact(b, point, adjacent, r, cy)? {
            return Ok(contact);
        }
        if let Some(contact) = stadium_vertical_contact(b, point, adjacent, r, cy)? {
            return Ok(contact);
        }
        Ok(point)
    }

    fn hexagon_contact(self, point: Point, adjacent: Point) -> Result<Point, LayoutError> {
        let b = self.rect;
        let inset = i128::from((b.h / 2).min(b.w / 4));
        let q = i128::from(b.h / 2);
        let w2 = i128::from(b.w / 2);
        if q <= 0 || w2 <= 0 {
            return Ok(point);
        }
        if point.y == adjacent.y && point.x != adjacent.x {
            let k = (i128::from(point.y) - i128::from(b.y) - q).abs();
            if k > q {
                return Ok(point);
            }
            let shift = inset * k / q;
            if point.x == b.x && adjacent.x < point.x {
                return Ok(Point {
                    x: checked_coord(i128::from(b.x) + shift)?,
                    ..point
                });
            }
            if i128::from(point.x) == i128::from(b.x) + i128::from(b.w) && adjacent.x > point.x {
                return Ok(Point {
                    x: checked_coord(i128::from(b.x) + i128::from(b.w) - shift)?,
                    ..point
                });
            }
            return Ok(point);
        }
        if point.x == adjacent.x && point.y != adjacent.y && inset > 0 {
            let kx = (i128::from(point.x) - i128::from(b.x) - w2).abs();
            if kx <= w2 - inset || kx > w2 {
                return Ok(point);
            }
            let shift = q * (kx - (w2 - inset)) / inset;
            if point.y == b.y && adjacent.y < point.y {
                return Ok(Point {
                    y: checked_coord(i128::from(b.y) + shift)?,
                    ..point
                });
            }
            if i128::from(point.y) == i128::from(b.y) + i128::from(b.h) && adjacent.y > point.y {
                return Ok(Point {
                    y: checked_coord(i128::from(b.y) + i128::from(b.h) - shift)?,
                    ..point
                });
            }
        }
        Ok(point)
    }

    fn slanted_contact(self, point: Point, adjacent: Point) -> Result<Point, LayoutError> {
        if point.x == adjacent.x && point.y != adjacent.y {
            let b = self.rect;
            let top = point.y == b.y && adjacent.y < point.y;
            let bottom =
                i128::from(point.y) == i128::from(b.y) + i128::from(b.h) && adjacent.y > point.y;
            if !top && !bottom {
                return Ok(point);
            }
            return Ok(
                vertical_polygon_contact(&slanted_polygon(b, self.kind), point, top)?
                    .unwrap_or(point),
            );
        }
        if point.y != adjacent.y || point.x == adjacent.x {
            return Ok(point);
        }
        let b = self.rect;
        let h = i128::from(b.h);
        let t = i128::from(point.y) - i128::from(b.y);
        if h <= 0 || t < 0 || t > h {
            return Ok(point);
        }
        let inset = i128::from((b.h / 2).min(b.w / 4));
        let (left_shift, right_shift) = match self.kind {
            PortKind::LeanRight => (inset * (h - t) / h, inset * t / h),
            PortKind::LeanLeft => (inset * t / h, inset * (h - t) / h),
            PortKind::TrapBottom => (inset * (h - t) / h, inset * (h - t) / h),
            PortKind::TrapTop => (inset * t / h, inset * t / h),
            PortKind::Odd => {
                let q = i128::from(b.h / 2);
                if q <= 0 {
                    return Ok(point);
                }
                let k = (i128::from(point.y) - i128::from(b.y) - q).abs();
                if k > q {
                    return Ok(point);
                }
                (inset * (q - k) / q, 0)
            }
            _ => (0, 0),
        };
        if point.x == b.x && adjacent.x < point.x {
            Ok(Point {
                x: checked_coord(i128::from(b.x) + left_shift)?,
                ..point
            })
        } else if i128::from(point.x) == i128::from(b.x) + i128::from(b.w) && adjacent.x > point.x {
            Ok(Point {
                x: checked_coord(i128::from(b.x) + i128::from(b.w) - right_shift)?,
                ..point
            })
        } else {
            Ok(point)
        }
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    #[test]
    fn tall_stadium_vertical_contact_uses_lower_cap_center() {
        let outline = Outline {
            rect: Rect {
                x: 100,
                y: 200,
                w: 56,
                h: 104,
            },
            kind: PortKind::Stadium,
        };
        let contact = outline
            .stadium_contact(Point { x: 140, y: 304 }, Point { x: 140, y: 305 })
            .unwrap();
        assert_eq!(contact, Point { x: 140, y: 301 });
    }
}
