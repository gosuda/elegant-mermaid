//! Extent, canvas margin, and the integer frame of the timeline planner.

use crate::geom::Rect;
use crate::layout::layered::LayoutError;
use crate::scene::Profile;

use super::gitgraph::{Area, Vec2};
use super::result::Frame;
use super::timeline::{Planner, TimelineResult};

impl Planner<'_> {
    pub fn is_cell(&self) -> bool {
        self.profile == Profile::Cell
    }

    fn point_area(&self, at: Vec2) -> Area {
        let side = i64::from(self.is_cell());
        Area {
            x: at.x,
            y: at.y,
            w: side,
            h: side,
        }
    }

    fn extent(&self) -> Area {
        let mut extent = self.point_area(self.axis[0]);
        extent = extent.union(self.point_area(self.axis[1]));
        if self.input.title.is_some() {
            extent = extent.union(self.title);
        }
        for area in &self.sections {
            extent = extent.union(*area);
        }
        for (i, period) in self.periods.iter().enumerate() {
            extent = extent.union(*period);
            for area in &self.events[i] {
                extent = extent.union(*area);
            }
            for &at in self.routes[i].iter().flatten() {
                extent = extent.union(self.point_area(at));
            }
        }
        extent
    }

    pub fn result(&self) -> Result<TimelineResult, LayoutError> {
        let extent = self.extent();
        let margin = self.c.canvas_margin;
        let mut frame = Frame::new(extent, margin);
        let canvas = frame.canvas(extent, margin);
        let title = if self.input.title.is_some() {
            frame.rect(self.title)
        } else {
            Rect {
                x: 0,
                y: 0,
                w: 0,
                h: 0,
            }
        };
        let sections = self.sections.iter().map(|&a| frame.rect(a)).collect();
        let mut periods = Vec::new();
        let mut events = Vec::new();
        let mut routes = Vec::new();
        for (i, period) in self.periods.iter().enumerate() {
            periods.push(frame.rect(*period));
            events.push(self.events[i].iter().map(|&a| frame.rect(a)).collect());
            routes.push(self.routes[i].iter().map(|r| frame.points(r)).collect());
        }
        if frame.overflowed() {
            return Err(LayoutError::Overflow);
        }
        let mut result = TimelineResult {
            canvas,
            title,
            sections,
            periods,
            events,
            routes,
            groups: Vec::new(),
        };
        result.groups = self.paint(&mut frame, &result);
        if frame.overflowed() {
            return Err(LayoutError::Overflow);
        }
        Ok(result)
    }
}
