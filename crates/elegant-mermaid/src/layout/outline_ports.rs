use std::collections::BTreeMap;

use super::{input::Input, layered::LayoutError};
use crate::geom::{Point, Rect};
use crate::scene::{BoxRole, Group, GroupRole, Item, Profile, Scene, ShapeStyle};

#[derive(Clone, Copy)]
struct Outline {
    rect: Rect,
    diamond: bool,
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
        let shape = node
            .shape
            .split_once(':')
            .map_or(node.shape.as_str(), |(id, _)| id);
        if matches!(
            shape,
            "choice" | "sm-circ" | "fr-circ" | "usecaseEllipse" | "usecaseBusiness"
        ) {
            outlines.insert(
                node.id.as_str(),
                Outline {
                    rect: placed.rect,
                    diamond: shape == "choice",
                },
            );
        }
    }
    if outlines.is_empty() {
        return Ok(());
    }
    let edges = groups.iter_mut().filter(|g| g.role == GroupRole::Edge);
    for ((group, route), model) in edges.zip(scene.routes()).zip(&input.routes) {
        let points = &route.points;
        if points.len() < 2 {
            continue;
        }
        let last = points.len() - 1;
        let start = contact(outlines.get(route.from.as_str()), points[0], points[1])?;
        let end = contact(
            outlines.get(route.to.as_str()),
            points[last],
            points[last - 1],
        )?;
        if start == points[0] && end == points[last] {
            continue;
        }
        let mut first = !matches!(model.marker_start.as_str(), "" | "none");
        for item in &mut group.items {
            match item {
                Item::Polyline(line) if line.shape.style == ShapeStyle::Edge => {
                    line.points[0] = start;
                    line.points[last] = end;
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

fn contact(outline: Option<&Outline>, point: Point, adjacent: Point) -> Result<Point, LayoutError> {
    let Some(&outline) = outline else {
        return Ok(point);
    };
    let b = outline.rect;
    if b.w < 2 || b.h < 2 {
        return Ok(point);
    }
    if point.y == adjacent.y {
        return Ok(Point {
            x: outline.along(point, adjacent.x)?,
            ..point
        });
    }
    if point.x != adjacent.x {
        return Ok(point);
    }
    let transposed = Outline {
        rect: Rect {
            x: b.y,
            y: b.x,
            w: b.h,
            h: b.w,
        },
        ..outline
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

impl Outline {
    fn along(self, point: Point, neighbour: i32) -> Result<i32, LayoutError> {
        let b = self.rect;
        let lo = i128::from(b.x);
        let sign = if point.x == b.x && neighbour < point.x {
            -1
        } else if i128::from(point.x) == lo + i128::from(b.w) && neighbour > point.x {
            1
        } else {
            return Ok(point.x);
        };
        let r = i128::from(b.w / 2);
        let q = i128::from(b.h / 2);
        let k = (i128::from(point.y) - i128::from(b.y) - q).abs();
        if k > q {
            return Ok(point.x);
        }
        let reach = if self.diamond {
            r * (q - k) / q
        } else {
            (r * r * (q * q - k * k) / (q * q)).isqrt()
        };
        i32::try_from(lo + r + sign * reach).map_err(|_| LayoutError::Overflow)
    }
}
