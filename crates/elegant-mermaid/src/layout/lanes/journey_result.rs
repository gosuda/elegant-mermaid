//! Extent, canvas margin, and the integer frame of the journey planner.

use crate::geom::Rect;
use crate::layout::layered::LayoutError;
use crate::scene::Profile;

use super::gitgraph::{Area, Vec2};
use super::journey::{JourneyResult, Planner};
use super::result::Frame;

impl Planner<'_> {
    pub fn is_cell(&self) -> bool {
        self.profile == Profile::Cell
    }

    fn face_area(&self, at: Vec2) -> Area {
        if self.is_cell() {
            return Area {
                x: at.x,
                y: at.y,
                w: 1,
                h: 1,
            };
        }
        let r = self.c.face_radius;
        Area {
            x: at.x - r,
            y: at.y - r,
            w: 2 * r,
            h: 2 * r,
        }
    }

    fn extent(&self) -> Area {
        let mut all: Vec<Area> = Vec::new();
        if self.input.title.is_some() {
            all.push(self.title);
        }
        all.extend(&self.frames);
        all.extend(&self.tasks);
        all.extend(self.faces.iter().map(|&at| self.face_area(at)));
        all.split_first()
            .map_or_else(Area::default, |(first, rest)| {
                rest.iter().fold(*first, |extent, area| extent.union(*area))
            })
    }

    pub fn result(&self) -> Result<JourneyResult, LayoutError> {
        let extent = self.extent();
        let margin = self.c.canvas_margin;
        let mut frame = Frame::new(extent, margin);
        let canvas = frame.canvas(extent, margin);
        let mut result = JourneyResult {
            canvas,
            title: Rect {
                x: 0,
                y: 0,
                w: 0,
                h: 0,
            },
            frames: frame.rects(&self.frames),
            bands: frame.rects(&self.bands),
            tasks: frame.rects(&self.tasks),
            people: frame.rects(&self.people),
            faces: Vec::new(),
            groups: Vec::new(),
        };
        if self.input.title.is_some() {
            result.title = frame.rect(self.title);
        }
        result.faces = self.faces.iter().map(|&at| frame.point(at)).collect();
        if frame.overflowed() {
            return Err(LayoutError::Overflow);
        }
        result.groups = self.paint(&mut frame, &result);
        if frame.overflowed() {
            return Err(LayoutError::Overflow);
        }
        Ok(result)
    }
}
