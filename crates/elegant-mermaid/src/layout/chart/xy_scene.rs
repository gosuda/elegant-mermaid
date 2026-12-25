//! The display list of the xychart plan: axes, bars, line paths, legend markers, and texts.

use crate::geom::{GeomError, Point, floor_div};
use crate::measure::Role;
use crate::model::chart::{Plot, PlotKind, Point as ChartPoint};
use crate::scene::{
    EllipseItem, Group, GroupRole, Item, Line, PathCommand, PathItem, PolygonItem, PolylineItem,
    RectItem, Shape, ShapeStyle, TextItem, TextRole, TextStyle, Width,
};

use super::tick_labels::TickSelection;
use super::xy::{Placed, XyPlan};
use super::xy_axis::{Axis, Position};
use super::xy_spec::{BoxKind, BoxSpec, LabelKind};
use super::{Area, LayoutError, to_i32};

const SERIES_COUNT: usize = 12;
const LINE_STYLES: [Line; 3] = [Line::Solid, Line::Dashed, Line::Dotted];

#[derive(Debug, Clone, Copy)]
struct Segment {
    from: (i64, i64),
    to: (i64, i64),
}

fn point_of(x: i64, y: i64) -> Result<Point, LayoutError> {
    Ok(Point {
        x: to_i32(x)?,
        y: to_i32(y)?,
    })
}

fn polygon_points(coords: &[(i64, i64)]) -> Result<Vec<Point>, LayoutError> {
    coords.iter().map(|&(x, y)| point_of(x, y)).collect()
}

fn series_of(plot: usize) -> u8 {
    u8::try_from(plot % SERIES_COUNT).unwrap_or(0)
}

fn bar_shape(plot: usize) -> Shape {
    Shape::plain(ShapeStyle::Series).with_series(series_of(plot))
}

fn line_shape(plot: usize) -> Shape {
    Shape::plain(ShapeStyle::SeriesLine)
        .with_series(series_of(plot))
        .with_width(Width::Emphasis)
        .with_line(LINE_STYLES[plot % LINE_STYLES.len()])
}

fn point_marker_shape(plot: usize) -> Shape {
    Shape::plain(ShapeStyle::SeriesLine)
        .with_series(series_of(plot))
        .with_width(Width::Emphasis)
        .with_line(Line::Solid)
}

fn text_role(role: Role) -> TextRole {
    match role {
        Role::Title => TextRole::Title,
        Role::Body => TextRole::Body,
        _ => TextRole::Label,
    }
}

fn line_runs(plot: &Plot) -> Vec<Vec<&ChartPoint>> {
    let mut runs: Vec<Vec<&ChartPoint>> = Vec::new();
    let mut open = false;
    for point in &plot.points {
        if !point.present {
            open = false;
        } else if let (true, Some(run)) = (open, runs.last_mut()) {
            run.push(point);
        } else {
            runs.push(vec![point]);
            open = true;
        }
    }
    runs
}

impl XyPlan<'_> {
    fn placed(&self) -> Result<&Placed, LayoutError> {
        self.placed.as_ref().ok_or(GeomError::Domain)
    }

    fn point_marker(&self, plot: usize, cx: i64, cy: i64) -> Result<Vec<Item>, LayoutError> {
        let r = floor_div(2 * self.c.legend_marker, 7);
        let d = floor_div(self.c.legend_marker, 3);
        if r <= 0 || d <= 0 {
            return Ok(Vec::new());
        }
        let plate = Shape::plain(ShapeStyle::Plate);
        let stroke = point_marker_shape(plot);
        match (plot / 3) % 4 {
            0 => {
                let center = point_of(cx, cy)?;
                let rx = to_i32(r)?;
                Ok(vec![
                    Item::Ellipse(EllipseItem {
                        shape: plate,
                        cx: center.x,
                        cy: center.y,
                        rx,
                        ry: rx,
                    }),
                    Item::Ellipse(EllipseItem {
                        shape: stroke,
                        cx: center.x,
                        cy: center.y,
                        rx,
                        ry: rx,
                    }),
                ])
            }
            1 => {
                let points = polygon_points(&[
                    (cx - r, cy - r),
                    (cx + r, cy - r),
                    (cx + r, cy + r),
                    (cx - r, cy + r),
                ])?;
                Ok(vec![
                    Item::Polygon(PolygonItem {
                        shape: plate,
                        points: points.clone(),
                    }),
                    Item::Polygon(PolygonItem {
                        shape: stroke,
                        points,
                    }),
                ])
            }
            2 => {
                let points =
                    polygon_points(&[(cx, cy - d), (cx + d, cy), (cx, cy + d), (cx - d, cy)])?;
                Ok(vec![
                    Item::Polygon(PolygonItem {
                        shape: plate,
                        points: points.clone(),
                    }),
                    Item::Polygon(PolygonItem {
                        shape: stroke,
                        points,
                    }),
                ])
            }
            _ => {
                let points = polygon_points(&[(cx, cy - d), (cx + d, cy + r), (cx - d, cy + r)])?;
                Ok(vec![
                    Item::Polygon(PolygonItem {
                        shape: plate,
                        points: points.clone(),
                    }),
                    Item::Polygon(PolygonItem {
                        shape: stroke,
                        points,
                    }),
                ])
            }
        }
    }

    fn axis_base(a: &Axis) -> i64 {
        let (area, line) = (a.area, a.space.line);
        match a.position {
            Position::Bottom => area.y + floor_div(line, 2),
            Position::Left => area.x + area.w - line + floor_div(line, 2),
            Position::Top => area.y + area.h - line + floor_div(line, 2),
        }
    }

    fn axis_line(&self, a: &Axis) -> Segment {
        let (base, end) = (Self::axis_base(a), a.r1 - self.c.edge);
        match a.position {
            Position::Left => Segment {
                from: (base, a.r0),
                to: (base, end),
            },
            Position::Bottom | Position::Top => Segment {
                from: (a.r0, base),
                to: (end, base),
            },
        }
    }

    fn tick_segment(&self, a: &Axis, at: i64) -> Segment {
        let (area, sp, base) = (a.area, a.space, Self::axis_base(a));
        match a.position {
            Position::Bottom => Segment {
                from: (at, base),
                to: (at, area.y + sp.line + sp.tick - self.c.edge),
            },
            Position::Left => Segment {
                from: (base, at),
                to: (area.x + area.w - sp.line - sp.tick, at),
            },
            Position::Top => Segment {
                from: (at, base),
                to: (at, area.y + area.h - sp.line - sp.tick),
            },
        }
    }

    fn axis_segments(&self, a: &Axis) -> Vec<Segment> {
        let mut out = vec![self.axis_line(a)];
        out.extend((0..a.count()).map(|k| self.tick_segment(a, a.tick_position(k, self.c.edge))));
        out
    }

    fn axis_items(&self, a: &Axis) -> Result<Vec<Item>, LayoutError> {
        let mut out = Vec::new();
        for (i, s) in self.axis_segments(a).iter().enumerate() {
            let unused = if i == 0 {
                a.space.line == 0
            } else {
                a.space.tick == 0
            };
            if unused || s.from == s.to {
                continue;
            }
            out.push(Item::Polyline(PolylineItem {
                shape: Shape::plain(ShapeStyle::Rule),
                points: vec![point_of(s.from.0, s.from.1)?, point_of(s.to.0, s.to.1)?],
                corner: 0,
            }));
        }
        Ok(out)
    }

    pub(crate) fn groups(&mut self) -> Result<Vec<Group>, LayoutError> {
        let mut groups = Vec::new();
        if !self.cell {
            let placed = self.placed.as_mut().ok_or(GeomError::Domain)?;
            let mut blockers = Vec::new();
            let mut x_ticks = Vec::new();
            let mut y_ticks = Vec::new();
            for (i, spec) in self.specs.iter().enumerate() {
                match spec.kind {
                    LabelKind::XTick => x_ticks.push(i),
                    LabelKind::YTick => y_ticks.push(i),
                    LabelKind::Title | LabelKind::XTitle | LabelKind::YTitle if placed.shown[i] => {
                        blockers.push(placed.label_rects[i]);
                    }
                    _ => {}
                }
            }
            let mut ticks = TickSelection {
                rects: &placed.label_rects,
                shown: &mut placed.shown,
                blockers: &blockers,
            };
            for (axis, indices) in [(&self.x, x_ticks), (&self.y, y_ticks)] {
                let direction = if axis.position == Position::Left {
                    crate::geom::Axis::Y
                } else {
                    crate::geom::Axis::X
                };
                ticks.select(direction, indices)?;
            }
        }
        let mut axes = self.axis_items(&self.x)?;
        axes.extend(self.axis_items(&self.y)?);
        if !axes.is_empty() {
            groups.push(Group::new(GroupRole::Decor, "").with_items(axes));
        }
        for (i, b) in self.boxes.iter().enumerate() {
            let mut items = self.box_items(i, b)?;
            items.extend(self.text_items(&b.id)?);
            groups.push(Group::new(GroupRole::Node, b.id.as_str()).with_items(items));
        }
        Ok(groups)
    }

    fn box_items(&self, i: usize, b: &BoxSpec) -> Result<Vec<Item>, LayoutError> {
        match b.kind {
            BoxKind::Plot => self.legend_markers(),
            BoxKind::Line => {
                let mut items = vec![self.line_path(b.plot)?];
                items.extend(self.line_markers(b.plot)?);
                Ok(items)
            }
            BoxKind::Bar => Ok(vec![Item::Rect(RectItem {
                shape: bar_shape(b.plot),
                rect: self.placed()?.box_rects[i],
            })]),
        }
    }

    fn line_path(&self, index: usize) -> Result<Item, LayoutError> {
        let mut commands = Vec::new();
        for run in line_runs(&self.xy.plots[index]) {
            for (j, point) in run.iter().enumerate() {
                let (x, y) = self.point_xy(point);
                let at = point_of(x, y)?;
                if j == 0 {
                    commands.push(PathCommand::Move(at));
                }
                if j > 0 || run.len() == 1 {
                    commands.push(PathCommand::Line(at));
                }
            }
        }
        Ok(Item::Path(PathItem {
            shape: line_shape(index),
            commands,
        }))
    }

    fn line_markers(&self, index: usize) -> Result<Vec<Item>, LayoutError> {
        let Some(&plot_rect) = self.placed()?.box_rects.first() else {
            return Ok(Vec::new());
        };
        if self.cell
            || self.c.legend_marker < 192
            || i64::from(plot_rect.w.min(plot_rect.h)) < self.c.legend_marker
        {
            return Ok(Vec::new());
        }
        let mut out = Vec::new();
        for run in line_runs(&self.xy.plots[index]) {
            let mut last_x = 0i64;
            let mut last_y = 0i64;
            for (j, point) in run.iter().enumerate() {
                let (x, y) = self.point_xy(point);
                let draw = if j == 0 {
                    true
                } else {
                    let dist = (x - last_x).abs().max((y - last_y).abs());
                    if j + 1 == run.len() {
                        dist >= self.c.legend_marker
                    } else {
                        dist >= 2 * self.c.legend_marker
                    }
                };
                if !draw {
                    continue;
                }
                out.extend(self.point_marker(index, x, y)?);
                last_x = x;
                last_y = y;
            }
        }
        Ok(out)
    }

    fn legend_markers(&self) -> Result<Vec<Item>, LayoutError> {
        if !self.legend_on {
            return Ok(Vec::new());
        }
        let c = self.c;
        let mut items = Vec::new();
        for (i, plot) in self.xy.plots.iter().enumerate() {
            let step = self.legend_lh + c.item_gap;
            let row = self.legend.y + c.legend_pad + i64::try_from(i).unwrap_or(i64::MAX) * step;
            let x = self.legend.x + c.legend_pad;
            let y = row + floor_div(self.legend_lh - c.legend_marker, 2);
            if plot.kind == PlotKind::Bar {
                items.push(Item::Rect(RectItem {
                    shape: bar_shape(i),
                    rect: Area::new(x, y, c.legend_marker, c.legend_marker).to_rect()?,
                }));
                continue;
            }
            let middle = y + floor_div(c.legend_marker, 2);
            items.push(Item::Path(PathItem {
                shape: line_shape(i),
                commands: vec![
                    PathCommand::Move(point_of(x, middle)?),
                    PathCommand::Line(point_of(x + c.legend_marker - c.edge, middle)?),
                ],
            }));
            if !self.cell && c.legend_marker >= 192 {
                items.extend(self.point_marker(
                    i,
                    x + floor_div(c.legend_marker - c.edge, 2),
                    middle,
                )?);
            }
        }
        Ok(items)
    }

    fn text_items(&self, owner: &str) -> Result<Vec<Item>, LayoutError> {
        let placed = self.placed()?;
        Ok(self
            .specs
            .iter()
            .enumerate()
            .filter(|(i, s)| s.owner == owner && placed.shown[*i])
            .map(|(i, _)| self.text_item(placed, i))
            .collect())
    }

    fn text_item(&self, placed: &Placed, i: usize) -> Item {
        let spec = &self.specs[i];
        let (role, size) = self.style_of(spec);
        let style = if matches!(spec.kind, LabelKind::XTick | LabelKind::YTick) {
            TextStyle::TextMuted
        } else {
            TextStyle::Text
        };
        let lines = self.texts[i]
            .lines
            .iter()
            .map(|line| line.runs.clone())
            .collect();
        Item::Text(TextItem {
            rect: placed.label_rects[i],
            role: text_role(role),
            size,
            align: placed.aligns[i],
            style,
            series: 0,
            lines,
        })
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use std::collections::BTreeSet;

    use crate::scene::{GroupRole, Item};

    fn marker_sig(item: &Item) -> Option<&'static str> {
        match item {
            Item::Ellipse(_) => Some("circle"),
            Item::Polygon(poly) => match poly.points.len() {
                3 => Some("triangle"),
                4 if poly.points[0].y == poly.points[1].y => Some("square"),
                4 => Some("diamond"),
                _ => None,
            },
            _ => None,
        }
    }

    #[test]
    fn twelve_line_series_emit_distinct_dash_and_marker_combinations_matching_legend() {
        let mut src = String::from("xychart\n  x-axis [a, b, c, d]\n  y-axis 0 --> 130\n");
        for i in 0..12 {
            let base = (i + 1) * 10;
            src.push_str(&format!(
                "  line \"S{}\" [{}, {}, {}, {}]\n",
                i + 1,
                base,
                base + 3,
                base + 1,
                base + 5
            ));
        }
        let doc = crate::parse(&src);
        let scene = crate::layout(&doc, &crate::LayoutOptions::default()).expect("xy layout");
        let plot = scene
            .items()
            .iter()
            .find(|g| g.role == GroupRole::Node && g.owner == "plot")
            .expect("plot group");

        let mut legend_pairs = Vec::new();
        let mut idx = 0;
        while idx < plot.items.len() {
            if let Item::Path(path) = &plot.items[idx] {
                let sig = marker_sig(&plot.items[idx + 2]).expect("legend marker shape");
                legend_pairs.push(format!("{}:{sig}", path.shape.line.as_str()));
                idx += 3;
            } else {
                idx += 1;
            }
        }
        assert_eq!(legend_pairs.len(), 12);

        let mut seen = BTreeSet::new();
        for (i, expected) in legend_pairs.iter().enumerate() {
            let owner = format!("p{i}");
            let group = scene
                .items()
                .iter()
                .find(|g| g.role == GroupRole::Node && g.owner == owner)
                .expect("series group");
            let Item::Path(path) = &group.items[0] else {
                panic!("expected line path first");
            };
            let sig = marker_sig(&group.items[2]).expect("trace marker shape");
            let combo = format!("{}:{sig}", path.shape.line.as_str());
            assert_eq!(&combo, expected);
            assert!(
                seen.insert(combo),
                "duplicate dash+marker combo at series {i}"
            );
        }
        assert_ne!(legend_pairs[0], legend_pairs[6]);
    }
}
