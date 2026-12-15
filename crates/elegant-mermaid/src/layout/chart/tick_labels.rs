use crate::geom::{Axis, GeomError, Rect, intersects};

pub(super) struct TickSelection<'a> {
    pub rects: &'a [Rect],
    pub shown: &'a mut [bool],
    pub blockers: &'a [Rect],
}

impl TickSelection<'_> {
    pub fn select(&mut self, axis: Axis, mut indices: Vec<usize>) -> Result<(), GeomError> {
        for &i in &indices {
            if self.shown[i] {
                self.shown[i] = self.eligible(self.rects[i])?;
            }
        }
        indices.retain(|&i| self.shown[i]);
        if indices.len() < 2 {
            return Ok(());
        }
        let span = |i: usize| {
            let r = self.rects[i];
            let (start, size) = match axis {
                Axis::X => (r.x, r.w),
                Axis::Y => (r.y, r.h),
            };
            (i64::from(start), i64::from(start) + i64::from(size))
        };
        indices.sort_unstable_by_key(|&i| {
            let (left, right) = span(i);
            (left + right, i)
        });
        let gap = if axis == Axis::X { 4 * 64 } else { 0 };
        let mut end = span(indices[0]).1;
        let last = indices.len() - 1;
        let limit = span(indices[last]).0;
        let reserve = end + gap <= limit;
        let stop = if reserve { last } else { indices.len() };
        for &i in &indices[1..stop] {
            let (a, b) = span(i);
            if a < end + gap || (reserve && b + gap > limit) {
                self.shown[i] = false;
            } else {
                end = b;
            }
        }
        Ok(())
    }

    fn eligible(&self, rect: Rect) -> Result<bool, GeomError> {
        for &title in self.blockers {
            if intersects(rect, title)? {
                return Ok(false);
            }
        }
        Ok(rect.w > 0 && rect.h > 0)
    }
}
