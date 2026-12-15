//! The chart family (`spec/layout/charts.md`): scales, ticks, and the xychart layout.
//!
//! [`layout`] reads a [`Chart`] and returns the scene with its capped flag. The
//! integer scale rules live in [`scale`]; the xychart plan is split by phase.

mod cynefin;
mod cynefin_consts;
mod cynefin_route;
mod cynefin_scene;
mod cynefin_shape;
mod cynefin_spec;
mod cynefin_stack;
mod cynefin_text;
mod gantt;
mod gantt_place;
mod gantt_scene;
#[cfg(test)]
mod gantt_tests;
mod gantt_ticks;
mod info;
mod pie;
mod pie_scene;
mod quadrant;
mod quadrant_arrange;
mod quadrant_place;
mod quadrant_scene;
mod quadrant_spec;
mod radar;
mod radar_place;
mod radar_scene;
pub(crate) mod sankey;
pub mod scale;
mod tick_labels;
mod treemap;
mod treemap_squarify;
mod treemap_text;
pub(crate) mod venn;
mod wardley;
mod wardley_codec;
mod wardley_items;
mod wardley_layout;
mod wardley_place;
mod wardley_plan;
mod wardley_scene;
mod xy;
mod xy_arrange;
mod xy_axis;
mod xy_place;
mod xy_scene;
mod xy_spec;

#[cfg(test)]
mod quadrant_tests;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod wardley_tests;

use crate::geom::{GeomError, Rect, floor_div};
use crate::measure;
use crate::model::chart::{Chart, Kind};
use crate::scene::{Align, DumpOptions, Profile, Scene, SceneBox, SceneLabel};

use super::layered::LayoutError;

pub use cynefin::layout_cynefin;
pub use cynefin_spec::{Cynefin, CynefinDomain, CynefinTransition, Frame, cynefin_skeleton};
pub use info::{Info, InfoFrame, info_skeleton, layout_info};
pub(crate) use pie::{PiePayload, PieSection, layout_pie, pie_skeleton};
pub(crate) use quadrant::layout_quadrant;
pub(crate) use quadrant_spec::{
    NO_POINT_RADIUS, Quadrant, QuadrantPoint, skeleton as quadrant_skeleton,
};
pub use treemap::{Treemap, TreemapNode, layout_treemap, treemap_normalize, treemap_skeleton};
pub use wardley::{
    Wardley, WardleyAnnotation, WardleyFlow, WardleyForce, WardleyLink, WardleyNode, WardleyNote,
    WardleyPipeline, WardleyPoint, WardleySkeleton, WardleyStrategy, WardleyTrend,
};
pub use wardley_codec::{WardleyDump, decode_wardley};
pub use wardley_layout::layout_wardley;
pub use xy_spec::series_title;

pub(crate) const ZERO_RECT: Rect = Rect {
    x: 0,
    y: 0,
    w: 0,
    h: 0,
};

pub struct Skeleton {
    pub boxes: Vec<SceneBox>,
    pub labels: Vec<SceneLabel>,
}

pub fn layout(chart: &Chart, options: &DumpOptions) -> Result<(Scene, bool), LayoutError> {
    match chart.kind {
        Kind::XyChart => xy::layout_xy(chart, options),
        Kind::Radar => radar::layout_radar(chart, options),
        Kind::Gantt => gantt::layout_gantt(chart, options),
    }
}

pub fn model_skeleton(chart: &Chart) -> Result<Skeleton, LayoutError> {
    match chart.kind {
        Kind::XyChart => xy::skeleton(chart),
        Kind::Radar => radar::skeleton(chart),
        Kind::Gantt => gantt::skeleton(chart),
    }
}

pub(crate) fn constant(profile: Profile, name: &str) -> Result<i64, LayoutError> {
    let key = format!("{}.{name}", profile.as_str());
    crate::r#gen::layoutconst::LAYOUT_CONST
        .iter()
        .find(|row| row.name == key)
        .map(|row| i64::from(row.value))
        .ok_or(GeomError::Domain)
}

pub(crate) fn to_i32(value: i64) -> Result<i32, LayoutError> {
    let limit = i64::from(i32::MAX);
    if (-limit..=limit).contains(&value) {
        i32::try_from(value).map_err(|_| GeomError::Overflow)
    } else {
        Err(GeomError::Overflow)
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct Area {
    pub x: i64,
    pub y: i64,
    pub w: i64,
    pub h: i64,
}

impl Area {
    pub(crate) fn new(x: i64, y: i64, w: i64, h: i64) -> Area {
        Area { x, y, w, h }
    }

    pub(crate) fn to_rect(self) -> Result<Rect, LayoutError> {
        Ok(Rect {
            x: to_i32(self.x)?,
            y: to_i32(self.y)?,
            w: to_i32(self.w)?,
            h: to_i32(self.h)?,
        })
    }
}

/// Compare every caption against the same unshifted grid (charts-194, charts-195).
fn caption_x_bounds<'a>(
    min_x: i64,
    max_x: i64,
    captions: impl Iterator<Item = (Area, &'a [xy::MeasuredLine], Align)>,
) -> Result<(i64, i64), LayoutError> {
    const CELL_UNITS: i64 = 512;
    let total = measure::ceil_div(max_x - min_x, CELL_UNITS);
    let mut left = 0;
    let mut right = 0;
    for (area, lines, align) in captions {
        let mut widest = 0;
        for line in lines {
            let printable;
            let text = if line.text.contains(char::is_control) {
                printable = line.text.replace(char::is_control, "\u{fffd}");
                printable.as_str()
            } else {
                line.text.as_str()
            };
            widest = widest.max(i64::from(measure::cell_width(text)?));
        }
        let x = area.x - min_x;
        let a = floor_div(x, CELL_UNITS);
        let b = measure::ceil_div(x + area.w, CELL_UNITS);
        let start = match align {
            Align::Start => a,
            Align::End => b - widest,
            Align::Middle => a + floor_div(b - a - widest, 2),
        };
        left = left.max(-start);
        right = right.max(start + widest - total);
    }
    Ok((min_x - left * CELL_UNITS, max_x + right * CELL_UNITS))
}
