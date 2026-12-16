use super::{Axis, LayoutError, constant, meets_interior, move_caption, pipeline};
use crate::geom::{Point, Rect, Size, contains, inflate};
use crate::scene::{BoxRole, Dump, Group, GroupRole, Item, Profile};

struct Caption<'a> {
    dump: &'a Dump,
    items: &'a [Group],
    canvas: Rect,
    owner: usize,
    label: usize,
    gap: i32,
}

pub(super) fn improve_labels(
    dump: &mut Dump,
    items: &mut [Group],
    size: Size,
    spans: &pipeline::LabelSpans,
) -> Result<(), LayoutError> {
    if dump.options.profile != Profile::Vector {
        return Ok(());
    }
    let gap = (constant(dump.options.profile, "slot")? / 3).max(1);
    let canvas = Rect {
        x: 0,
        y: 0,
        w: size.w,
        h: size.h,
    };
    for label in 0..dump.labels.len() {
        let original = &dump.labels[label];
        let before = original.rect;
        if before.w <= 0 || before.h <= 0 {
            continue;
        }
        let Some(owner) = dump.routes.iter().position(|r| r.id == original.owner) else {
            continue;
        };
        let caption = Caption {
            dump,
            items,
            canvas,
            owner,
            label,
            gap,
        };
        if let Some(after) = caption.placement(before) {
            dump.labels[label].rect = after;
            move_caption(items, spans, &dump.labels[label], before)?;
        }
    }
    Ok(())
}

impl Caption<'_> {
    fn placement(&self, rect: Rect) -> Option<Rect> {
        let wire = &self.dump.routes[self.owner].points;
        if !route_clear(wire, rect, i64::from(self.gap) + 1) {
            return None;
        }
        let mut best = None;
        for pair in wire.windows(2) {
            self.segment(pair[0], pair[1], rect, &mut best);
        }
        best.map(|(_, candidate)| candidate)
    }

    fn segment(&self, a: Point, b: Point, rect: Rect, best: &mut Option<(i64, Rect)>) {
        let (along, cross) = if a.y == b.y {
            (Axis::X, Axis::Y)
        } else if a.x == b.x {
            (Axis::Y, Axis::X)
        } else {
            return;
        };
        let gap = i64::from(self.gap);
        let start = i64::from(along.value(a));
        let end = i64::from(along.value(b));
        let lo = start.min(end) + gap;
        let hi = start.max(end) - gap - i64::from(along.len(rect));
        if hi < lo {
            return;
        }
        let line = i64::from(cross.value(a));
        let clamped = i64::from(along.start(rect)).clamp(lo, hi);
        for (index, pos) in [clamped, lo + (hi - lo) / 2].into_iter().enumerate() {
            if index != 0 && pos == clamped {
                continue;
            }
            for side in [line + gap, line - gap - i64::from(cross.len(rect))] {
                let (x, y) = match along {
                    Axis::X => (pos, side),
                    Axis::Y => (side, pos),
                };
                self.consider(x, y, rect, best);
            }
        }
    }

    fn consider(&self, x: i64, y: i64, original: Rect, best: &mut Option<(i64, Rect)>) {
        let cost = (x - i64::from(original.x)).abs() + (y - i64::from(original.y)).abs();
        if best.is_some_and(|(prev, _)| cost >= prev) {
            return;
        }
        let (Ok(x), Ok(y)) = (i32::try_from(x), i32::try_from(y)) else {
            return;
        };
        let candidate = Rect { x, y, ..original };
        let Ok(padded) = inflate(candidate, self.gap) else {
            return;
        };
        if contains(self.canvas, padded) == Ok(true)
            && self.unoccupied(padded)
            && self.clear_of_wires(candidate)
        {
            *best = Some((cost, candidate));
        }
    }

    fn unoccupied(&self, padded: Rect) -> bool {
        if self.dump.boxes.iter().any(|b| {
            meets_interior(&b.rect, &padded)
                && (b.role != BoxRole::Group || b.exclusive || contains(b.rect, padded) != Ok(true))
        }) {
            return false;
        }
        if self
            .dump
            .labels
            .iter()
            .enumerate()
            .any(|(i, l)| i != self.label && meets_interior(&l.rect, &padded))
        {
            return false;
        }
        self.items
            .iter()
            .filter(|g| g.role == GroupRole::Group)
            .all(|g| {
                !g.items
                    .iter()
                    .any(|item| matches!(item, Item::Text(t) if meets_interior(&t.rect, &padded)))
            })
    }

    fn clear_of_wires(&self, rect: Rect) -> bool {
        let gap = i64::from(self.gap);
        self.dump
            .routes
            .iter()
            .enumerate()
            .all(|(i, r)| route_clear(&r.points, rect, if i == self.owner { gap } else { gap * 2 }))
    }
}

fn route_clear(points: &[Point], rect: Rect, need: i64) -> bool {
    let right = i64::from(rect.x) + i64::from(rect.w);
    let bottom = i64::from(rect.y) + i64::from(rect.h);
    points.windows(2).all(|pair| {
        let (a, b) = (pair[0], pair[1]);
        a == b
            || (i64::from(a.x.min(b.x)) - right)
                .max(i64::from(rect.x) - i64::from(a.x.max(b.x)))
                .max(i64::from(a.y.min(b.y)) - bottom)
                .max(i64::from(rect.y) - i64::from(a.y.max(b.y)))
                >= need
    })
}
