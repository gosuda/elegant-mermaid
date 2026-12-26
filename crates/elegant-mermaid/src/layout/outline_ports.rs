use std::collections::BTreeMap;

use super::{input::Input, layered::LayoutError};
use crate::geom::{Point, Rect};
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
        | "cross-circ" | "iconCircle" | "doublecircle" | "dbl-circ" | "bpmn-start"
        | "bpmn-end" | "bpmn-intermediate" | "bpmn-boundary" | "ellipse" => Some(PortKind::Ellipse),
        "cylinder" | "cyl" | "h-cyl" | "lin-cyl" | "bpmn-data-store" => Some(PortKind::Cylinder),
        "stadium" => Some(PortKind::Stadium),
        "hexagon" | "hex" => Some(PortKind::Hexagon),
        "lean_right" | "lean-r" => Some(PortKind::LeanRight),
        "lean_left" | "lean-l" => Some(PortKind::LeanLeft),
        "trapezoid" | "trap-b" => Some(PortKind::TrapBottom),
        "inv_trapezoid" | "trap-t" => Some(PortKind::TrapTop),
        "odd" => Some(PortKind::Odd),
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
    }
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
        } else if i128::from(point.y) == i128::from(b.y) + i128::from(b.h) && adjacent.y > point.y
        {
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
        if r <= 0 || point.y != adjacent.y || point.x == adjacent.x {
            return Ok(point);
        }
        let cy = i128::from(b.y) + i128::from(b.h / 2);
        let k = (i128::from(point.y) - cy).abs();
        if k > r {
            return Ok(point);
        }
        let reach = (r * r - k * k).isqrt();
        if point.x == b.x && adjacent.x < point.x {
            Ok(Point {
                x: checked_coord(i128::from(b.x) + r - reach)?,
                ..point
            })
        } else if i128::from(point.x) == i128::from(b.x) + i128::from(b.w) && adjacent.x > point.x
        {
            Ok(Point {
                x: checked_coord(i128::from(b.x) + i128::from(b.w) - r + reach)?,
                ..point
            })
        } else {
            Ok(point)
        }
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
        } else if i128::from(point.x) == i128::from(b.x) + i128::from(b.w) && adjacent.x > point.x
        {
            Ok(Point {
                x: checked_coord(i128::from(b.x) + i128::from(b.w) - right_shift)?,
                ..point
            })
        } else {
            Ok(point)
        }
    }
}
