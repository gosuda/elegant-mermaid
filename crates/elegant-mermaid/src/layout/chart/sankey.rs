use super::{Area, Skeleton, constant, to_i32};
use crate::geom::{GeomError, Point, Size};
use crate::measure::{self, Metric, Role};
use crate::model::sankey::Model;
use crate::scene::{
    Align, BoxRole, Direction, Dump, DumpOptions, DumpValue, Group, GroupRole, Item, PathCommand,
    PathItem, PolylineItem, Profile, RectItem, Run, Scene, SceneBox, SceneLabel, SceneRoute, Shape,
    ShapeStyle, TextItem, TextRole, TextStyle, Width,
};

#[path = "sankey_flow.rs"]
mod flow;
use flow::Flow;

pub fn node_id(index: usize) -> String {
    format!("n{index}")
}
pub fn link_id(index: usize) -> String {
    format!("l{index}")
}

pub fn labels(model: &Model) -> Result<Vec<String>, GeomError> {
    let show = model.config.get("showValues") != Some(&DumpValue::Bool(false));
    let mut incoming = vec![0_i64; model.nodes.len()];
    let mut outgoing = vec![0_i64; model.nodes.len()];
    for link in &model.links {
        if link.value.kind != crate::model::sankey::ValueKind::Finite {
            continue;
        }
        outgoing[link.source] = outgoing[link.source]
            .checked_add(link.value.thousandths)
            .ok_or(GeomError::Overflow)?;
        incoming[link.target] = incoming[link.target]
            .checked_add(link.value.thousandths)
            .ok_or(GeomError::Overflow)?;
    }
    model
        .nodes
        .iter()
        .enumerate()
        .map(|(i, node)| {
            if let Some(label) = &node.label {
                return Ok(label.clone());
            }
            let id = node.id.replace('\n', " ");
            if !show {
                return Ok(id);
            }
            let value = incoming[i]
                .max(outgoing[i])
                .checked_add(5)
                .ok_or(GeomError::Overflow)?
                .div_euclid(10)
                * 10;
            let negative = value < 0;
            let magnitude = value.unsigned_abs();
            let whole = magnitude / 1000;
            let fraction = magnitude % 1000;
            let mut text = format!("{}{whole}", if negative { "-" } else { "" });
            if fraction != 0 {
                text.push('.');
                text.push_str(format!("{fraction:03}").trim_end_matches('0'));
            }
            Ok(format!("{id}<br>{text}"))
        })
        .collect()
}

pub fn skeleton(model: &Model) -> Result<Skeleton, GeomError> {
    let mut skeleton = Skeleton {
        boxes: Vec::new(),
        labels: Vec::new(),
    };
    for (i, text) in labels(model)?.into_iter().enumerate() {
        skeleton.boxes.push(SceneBox {
            id: node_id(i),
            role: BoxRole::Node,
            rect: super::ZERO_RECT,
            parent: String::new(),
            exclusive: false,
        });
        if !text.is_empty() {
            skeleton.labels.push(SceneLabel {
                id: format!("n{i}.label"),
                owner: node_id(i),
                text,
                rect: super::ZERO_RECT,
                lines: Vec::new(),
            });
        }
    }
    Ok(skeleton)
}

struct Text {
    source: String,
    measured: MeasuredText,
}

struct MeasuredText {
    lines: Vec<String>,
    width: i64,
    height: i64,
    cell_width: i64,
    last_width: i64,
}

fn measure_lines(text: &str, target: i32, font_family: bool) -> Result<MeasuredText, GeomError> {
    let role = Role::Label;
    let metric = Metric::Vector {
        size_px: role.size_px(),
        weight: role.weight(),
        font_family,
    };
    let wrapped = measure::wrap(text, target, metric)?;
    let width = wrapped
        .iter()
        .map(|line| i64::from(line.width))
        .max()
        .unwrap_or(0);
    let last_width = wrapped
        .last()
        .map(|line| i64::from(line.width))
        .unwrap_or(0);
    let cell_width = wrapped.iter().try_fold(0_i64, |widest, line| {
        measure::cell_width(&line.text).map(|width| widest.max(i64::from(width) * 512))
    })?;
    let height = i64::try_from(wrapped.len()).map_err(|_| GeomError::Overflow)?
        * i64::from(role.line_height_px())
        * 64;
    let lines = wrapped.into_iter().map(|line| line.text).collect();
    Ok(MeasuredText {
        lines,
        width,
        height,
        cell_width,
        last_width,
    })
}

struct Plan<'a> {
    model: &'a Model,
    flow: Flow,
    width: i64,
    height: i64,
    node_width: i64,
    label_gap: i64,
    nodes: Vec<Area>,
    texts: Vec<Text>,
    places: Vec<Area>,
    aligns: Vec<Align>,
}

fn integer(model: &Model, key: &str, default: i64) -> Result<i64, GeomError> {
    match model.config.get(key) {
        Some(DumpValue::Integer(value)) => value.checked_mul(64).ok_or(GeomError::Overflow),
        _ => Ok(default),
    }
}

pub fn layout(model: &Model, options: &DumpOptions) -> Result<(Scene, bool), GeomError> {
    let width = integer(model, "width", constant(Profile::Vector, "sankey.width")?)?;
    let height = integer(model, "height", constant(Profile::Vector, "sankey.height")?)?;
    let mut padding = constant(Profile::Vector, "sankey.node_padding")?;
    if model.config.get("showValues") != Some(&DumpValue::Bool(false)) {
        padding += constant(Profile::Vector, "sankey.show_values_pad")?;
    }
    let iterations = u32::try_from(constant(Profile::Vector, "sankey.iterations")?)
        .map_err(|_| GeomError::Overflow)?;
    let flow = Flow::new(model, height, padding, iterations)?;
    let mut plan = Plan {
        model,
        flow,
        width,
        height,
        node_width: constant(Profile::Vector, "sankey.node_width")?,
        label_gap: constant(Profile::Vector, "sankey.label_gap")?,
        nodes: Vec::new(),
        texts: Vec::new(),
        places: Vec::new(),
        aligns: Vec::new(),
    };
    plan.arrange()?;
    Ok((plan.scene(options)?, false))
}

fn ribbon(from: Point, to: Point, width: i32) -> Result<Vec<PathCommand>, GeomError> {
    let mid = to_i32((i64::from(from.x) + i64::from(to.x)).div_euclid(2))?;
    let face = |p: Point| -> Result<(Point, Point), GeomError> {
        let top =
            p.y.checked_sub(width.div_euclid(2))
                .ok_or(GeomError::Overflow)?;
        let bottom = top.checked_add(width).ok_or(GeomError::Overflow)?;
        Ok((Point { y: top, ..p }, Point { y: bottom, ..p }))
    };
    let (a, d) = face(from)?;
    let (b, c) = face(to)?;
    let curve = |first: Point, last: Point| PathCommand::Curve {
        c1: Point { x: mid, ..first },
        c2: Point { x: mid, ..last },
        to: last,
    };
    Ok(vec![
        PathCommand::Move(a),
        curve(a, b),
        PathCommand::Line(c),
        curve(c, d),
        PathCommand::Close,
    ])
}

impl Plan<'_> {
    fn arrange(&mut self) -> Result<(), GeomError> {
        let alignment = match self.model.config.get("nodeAlignment") {
            Some(DumpValue::String(value)) => value.as_str(),
            _ => "justify",
        };
        self.flow.run(alignment)?;
        let depth = self
            .flow
            .nodes
            .iter()
            .map(|node| node.depth)
            .max()
            .unwrap_or(0);
        for node in &self.flow.nodes {
            let x = if depth == 0 {
                0
            } else {
                i64::try_from(node.layer)
                    .map_err(|_| GeomError::Overflow)?
                    .checked_mul(self.width - self.node_width)
                    .ok_or(GeomError::Overflow)?
                    .div_euclid(i64::try_from(depth).map_err(|_| GeomError::Overflow)?)
            };
            self.nodes
                .push(Area::new(x, node.y0, self.node_width, node.y1 - node.y0));
        }
        self.place_labels()?;
        self.normalize_canvas()
    }

    fn place_labels(&mut self) -> Result<(), GeomError> {
        let font_family = crate::scene::has_font_family(&self.model.config);
        let mut indices = Vec::with_capacity(self.nodes.len());
        let mut widest = 0;
        for (i, source) in labels(self.model)?.into_iter().enumerate() {
            let measured = measure_lines(&source, i32::MAX, font_family)?;
            if !source.is_empty() {
                indices.push(i);
                widest = widest.max(measured.width);
            }
            self.texts.push(Text { source, measured });
        }
        let pitch = self
            .nodes
            .iter()
            .map(|n| n.x)
            .filter(|&x| x > 0)
            .min()
            .unwrap_or(0);
        let room = (pitch - self.node_width - 2 * self.label_gap).max(0);
        let mut naturals: Vec<(usize, MeasuredText)> = Vec::new();
        for i in 0..self.nodes.len() {
            let node = self.nodes[i];
            let width = self.texts[i].measured.width;
            let (x, w, align) = if widest > room {
                self.crowded_label(i, room, &mut naturals)?
            } else if 2 * node.x < self.width {
                (node.x + node.w + self.label_gap, width, Align::Start)
            } else {
                ((node.x - self.label_gap - width).max(0), width, Align::End)
            };
            let h = self.texts[i].measured.height;
            let centre = (2 * node.y + node.h).div_euclid(2);
            let y = (centre - h.div_euclid(2)).clamp(0, (self.height - h).max(0));
            self.places.push(Area::new(x, y, w, h));
            self.aligns.push(align);
        }
        indices.sort_by_key(|&i| self.places[i].y);
        if widest > room {
            self.pull_exterior_labels(&indices);
        }
        for (k, &i) in indices.iter().enumerate() {
            self.separate_label(i, &indices[..k]);
        }
        self.restore_labels(naturals);
        Ok(())
    }

    fn fit_interior(
        &mut self,
        index: usize,
        room: i64,
        naturals: &mut Vec<(usize, MeasuredText)>,
    ) -> Result<bool, GeomError> {
        let budget = room + self.label_gap;
        let natural = &self.texts[index].measured;
        let (width, cells) = (natural.width, natural.cell_width);
        if width <= room && cells <= budget {
            return Ok(true);
        }
        let target = if cells > budget {
            budget
                .checked_mul(width)
                .ok_or(GeomError::Overflow)?
                .div_euclid(cells)
                .min(room)
        } else {
            room
        };
        let values = self.model.config.get("showValues") != Some(&DumpValue::Bool(false));
        if target < i64::from(Role::Label.line_height_px()) * 64
            || (values && natural.lines.len() > 1 && natural.last_width > target)
        {
            return Ok(false);
        }
        let wrapped = measure_lines(
            &self.texts[index].source,
            i32::try_from(target).map_err(|_| GeomError::Overflow)?,
            crate::scene::has_font_family(&self.model.config),
        )?;
        if wrapped.width > room || wrapped.height > self.height || wrapped.cell_width > budget {
            return Ok(false);
        }
        let natural = std::mem::replace(&mut self.texts[index].measured, wrapped);
        if self.texts[index].measured.lines.len() > natural.lines.len() {
            naturals.push((index, natural));
        }
        Ok(true)
    }

    fn crowded_label(
        &mut self,
        index: usize,
        room: i64,
        naturals: &mut Vec<(usize, MeasuredText)>,
    ) -> Result<(i64, i64, Align), GeomError> {
        let node = self.nodes[index];
        let right = self.width <= node.w || 2 * node.x + node.w >= self.width;
        let interior = node.x > 0
            && node.x + node.w < self.width
            && self.fit_interior(index, room, naturals)?;
        let text = &self.texts[index].measured;
        let (left, start, w) = if interior {
            (
                node.x - self.label_gap,
                node.x + node.w + self.label_gap,
                text.width,
            )
        } else {
            let clearance = self.label_gap + i64::from(Role::Label.line_height_px()) * 64;
            (
                -clearance,
                self.width.max(node.w) + clearance,
                text.width.max(text.cell_width),
            )
        };
        Ok(if right {
            (start, w, Align::Start)
        } else {
            (left - w, w, Align::End)
        })
    }

    fn pull_exterior_labels(&mut self, indices: &[usize]) {
        let (mut left, mut right) = (self.height, self.height);
        for &i in indices.iter().rev() {
            let place = &mut self.places[i];
            let bottom = if place.x < 0 {
                &mut left
            } else if place.x >= self.width {
                &mut right
            } else {
                continue;
            };
            place.y = place.y.min(*bottom - place.h).max(0);
            *bottom = place.y;
        }
    }

    fn normalize_canvas(&mut self) -> Result<(), GeomError> {
        let mut rectangles = self.nodes.iter().copied().chain(
            self.places
                .iter()
                .zip(&self.texts)
                .filter(|(_, text)| !text.source.is_empty())
                .map(|(place, _)| *place),
        );
        let (min_x, mut min_y, max_x, mut max_y) = rectangles.try_fold(
            (0_i64, 0_i64, self.width, self.height),
            |(min_x, min_y, max_x, max_y), rect| {
                let right = rect.x.checked_add(rect.w).ok_or(GeomError::Overflow)?;
                let bottom = rect.y.checked_add(rect.h).ok_or(GeomError::Overflow)?;
                Ok::<_, GeomError>((
                    min_x.min(rect.x),
                    min_y.min(rect.y),
                    max_x.max(right),
                    max_y.max(bottom),
                ))
            },
        )?;
        for link in &self.flow.links {
            min_y = min_y.min(link.y0).min(link.y1);
            max_y = max_y.max(link.y0).max(link.y1);
        }
        let dx = min_x.checked_neg().ok_or(GeomError::Overflow)?;
        let dy = min_y.checked_neg().ok_or(GeomError::Overflow)?;
        for rect in self.nodes.iter_mut().chain(self.places.iter_mut()) {
            rect.x = rect.x.checked_add(dx).ok_or(GeomError::Overflow)?;
            rect.y = rect.y.checked_add(dy).ok_or(GeomError::Overflow)?;
        }
        for link in &mut self.flow.links {
            link.y0 = link.y0.checked_add(dy).ok_or(GeomError::Overflow)?;
            link.y1 = link.y1.checked_add(dy).ok_or(GeomError::Overflow)?;
        }
        self.width = max_x.checked_add(dx).ok_or(GeomError::Overflow)?;
        self.height = max_y.checked_add(dy).ok_or(GeomError::Overflow)?;
        Ok(())
    }

    fn reach(&self, index: usize) -> Area {
        Self::reach_rect(
            self.places[index],
            self.aligns[index],
            self.texts[index].measured.cell_width,
        )
    }

    fn reach_rect(place: Area, align: Align, cell_width: i64) -> Area {
        let width = place.w.max(cell_width) + 1024;
        let left = if align == Align::End {
            place.x + place.w + 512 - width
        } else {
            place.x - 512
        };
        Area::new(left, place.y, width, place.h)
    }

    fn separate_label(&mut self, index: usize, previous: &[usize]) {
        let mut moved = true;
        while moved {
            moved = false;
            for &other in previous {
                let a = self.reach(index);
                let b = self.reach(other);
                if !a.overlaps(&b) {
                    continue;
                }
                self.places[index].y = self.places[other].y + self.places[other].h;
                moved = true;
            }
        }
    }

    fn restore_labels(&mut self, mut naturals: Vec<(usize, MeasuredText)>) {
        for row in [0, -1, 1] {
            naturals.retain_mut(|(index, natural)| {
                let i = *index;
                let first = self.aligns[i];
                let second = if first == Align::Start {
                    Align::End
                } else {
                    Align::Start
                };
                let spare = (self.places[i].h - natural.height) / 2;
                let dy = row * spare.min(i64::from(Role::Label.line_height_px()) * 64);
                for align in [first, second] {
                    if let Some(place) = self.natural_place(i, natural, align, dy) {
                        self.places[i] = place;
                        self.aligns[i] = align;
                        std::mem::swap(&mut self.texts[i].measured, natural);
                        return false;
                    }
                }
                true
            });
        }
    }

    fn natural_place(
        &self,
        index: usize,
        natural: &MeasuredText,
        align: Align,
        dy: i64,
    ) -> Option<Area> {
        if natural.height > self.height {
            return None;
        }
        let node = self.nodes[index];
        let gap = self.label_gap;
        let occupied_width = natural.width.max(natural.cell_width);
        let (x, occupied_x) = if align == Align::End {
            let right = node.x - gap;
            (right - natural.width, right - occupied_width)
        } else {
            let left = node.x + node.w + gap;
            (left, left)
        };
        if occupied_x < 0 || occupied_x + occupied_width > self.width {
            return None;
        }
        let centre = (2 * node.y + node.h).div_euclid(2);
        let y = (centre - natural.height.div_euclid(2))
            .clamp(0, (self.height - natural.height).max(0))
            + dy;
        if y < 0 || y + natural.height > self.height {
            return None;
        }
        let occupied = Area::new(occupied_x, y, occupied_width, natural.height);
        for &other in &self.nodes {
            let expanded = Area::new(
                other.x - gap,
                other.y - gap,
                other.w + 2 * gap,
                other.h + 2 * gap,
            );
            if occupied.overlaps(&expanded) {
                return None;
            }
        }
        let candidate = Area::new(x, y, natural.width, natural.height);
        let reach = Self::reach_rect(candidate, align, natural.cell_width);
        for (other, text) in self.texts.iter().enumerate() {
            if other == index || text.source.is_empty() {
                continue;
            }
            if reach.overlaps(&self.reach(other)) {
                return None;
            }
        }
        Some(candidate)
    }

    fn label_guides(&self) -> Result<Vec<Item>, GeomError> {
        let mut guides = Vec::new();
        for (i, label) in self.places.iter().enumerate() {
            if self.texts[i].source.is_empty() {
                continue;
            }
            let node = self.nodes[i];
            let (face, tip) = if self.aligns[i] == Align::End {
                (node.x, label.x + label.w + self.label_gap)
            } else {
                (node.x + node.w, label.x - self.label_gap)
            };
            if face != tip {
                guides.push(Item::Polyline(PolylineItem {
                    shape: Shape::plain(ShapeStyle::Rule),
                    points: vec![
                        Point {
                            x: to_i32(face)?,
                            y: to_i32(node.y + node.h / 2)?,
                        },
                        Point {
                            x: to_i32(tip)?,
                            y: to_i32(label.y + label.h / 2)?,
                        },
                    ],
                    corner: 0,
                }));
            }
        }
        Ok(guides)
    }

    fn scene(&self, options: &DumpOptions) -> Result<Scene, GeomError> {
        let mut options = options.clone();
        options.profile = Profile::Vector;
        options.direction = Direction::Tb;
        let mut dump = Dump::new("sankey", options);
        let mut groups = Vec::new();
        let guides = self.label_guides()?;
        if !guides.is_empty() {
            groups.push(Group::new(GroupRole::Decor, "").with_items(guides));
        }
        for (i, link) in self.flow.links.iter().enumerate() {
            let source = self.nodes[link.source];
            let target = self.nodes[link.target];
            let from = Point {
                x: to_i32(source.x + source.w)?,
                y: to_i32(link.y0)?,
            };
            let to = Point {
                x: to_i32(target.x)?,
                y: to_i32(link.y1)?,
            };
            dump.routes.push(SceneRoute {
                id: link_id(i),
                from: node_id(link.source),
                to: node_id(link.target),
                orthogonal: false,
                points: vec![from, to],
                marker_start: String::new(),
                marker_end: String::new(),
                stroke: String::new(),
            });
            let width = to_i32(link.width)?;
            let mut shape = Shape::plain(ShapeStyle::SeriesFlow)
                .with_series(u8::try_from(link.source % 12).map_err(|_| GeomError::Overflow)?);
            shape.width = Width::Units(width);
            let path = Item::Path(PathItem {
                shape,
                commands: ribbon(from, to, width)?,
            });
            groups.push(Group::new(GroupRole::Edge, link_id(i)).with_items(vec![path]));
        }
        for (i, node) in self.nodes.iter().enumerate() {
            let rect = node.to_rect()?;
            dump.boxes.push(SceneBox {
                id: node_id(i),
                role: BoxRole::Node,
                rect,
                parent: String::new(),
                exclusive: false,
            });
            let shape = Shape::plain(ShapeStyle::Series)
                .with_series(u8::try_from(i % 12).map_err(|_| GeomError::Overflow)?);
            let mut items = vec![Item::Rect(RectItem { shape, rect })];
            let text = &self.texts[i];
            if !text.source.is_empty() {
                let rect = self.places[i].to_rect()?;
                dump.labels.push(SceneLabel {
                    id: format!("n{i}.label"),
                    owner: node_id(i),
                    text: text.source.clone(),
                    rect,
                    lines: text.measured.lines.clone(),
                });
                items.push(Item::Text(TextItem {
                    rect,
                    role: TextRole::Label,
                    size: Role::Label.size_px(),
                    align: self.aligns[i],
                    style: TextStyle::Text,
                    series: 0,
                    lines: text
                        .measured
                        .lines
                        .iter()
                        .map(|line| {
                            vec![Run {
                                text: line.clone(),
                                bold: false,
                                italic: false,
                            }]
                        })
                        .collect(),
                }));
            }
            groups.push(Group::new(GroupRole::Node, node_id(i)).with_items(items));
        }
        Ok(Scene::new(
            Size {
                w: to_i32(self.width)?,
                h: to_i32(self.height)?,
            },
            dump,
            groups,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::geom::Rect;

    fn check_face(top: Point, bottom: Point, center: Point, width: i32, node: Rect) {
        assert_eq!(top.x, center.x);
        assert_eq!(bottom.x, center.x);
        assert!(top.y >= node.y);
        assert!(bottom.y <= node.y + node.h);
        assert_eq!(bottom.y - top.y, width);
        assert_eq!(center.y - top.y, width / 2);
    }

    fn check_ribbon(scene: &Scene, route: &SceneRoute) -> Result<i32, String> {
        let edge = scene
            .items()
            .iter()
            .find(|g| g.role == GroupRole::Edge && g.owner == route.id)
            .ok_or("missing flow")?;
        let [Item::Path(path)] = edge.items.as_slice() else {
            return Err("expected a single ribbon".into());
        };
        let Width::Units(width) = path.shape.width else {
            return Err("expected width in layout units".into());
        };
        let [
            PathCommand::Move(a),
            PathCommand::Curve { c1, c2, to: b },
            PathCommand::Line(c),
            PathCommand::Curve {
                c1: c3,
                c2: c4,
                to: d,
            },
            PathCommand::Close,
        ] = path.commands.as_slice()
        else {
            return Err("flow is not a closed ribbon".into());
        };
        let node = |id: &str| {
            scene
                .boxes()
                .iter()
                .find(|n| n.id == id)
                .map(|n| n.rect)
                .ok_or("missing flow node")
        };
        let [from, to] = route.points.as_slice() else {
            return Err("expected two route ends".into());
        };
        let source = node(&route.from)?;
        let target = node(&route.to)?;
        assert_eq!((from.x, to.x), (source.x + source.w, target.x));
        assert!(width >= 0);
        check_face(*a, *d, *from, width, source);
        check_face(*b, *c, *to, width, target);
        let mid = (i64::from(from.x) + i64::from(to.x)).div_euclid(2);
        for (control, corner) in [(c1, a), (c2, b), (c3, c), (c4, d)] {
            assert_eq!((i64::from(control.x), control.y), (mid, corner.y));
        }
        Ok(width)
    }

    fn chart(source: &str) -> Result<Scene, String> {
        crate::layout(&crate::parse(source), &crate::LayoutOptions::default())
            .map_err(|e| e.to_string())
    }

    #[test]
    fn single_link_ribbon_faces_center_on_route_ends() -> Result<(), String> {
        let s = chart("---\nconfig:\n  sankey:\n    height: 401\n---\nsankey\nA,B,1\n")?;
        assert_eq!(s.routes().len(), 1);
        let width = check_ribbon(&s, &s.routes()[0])?;
        assert_eq!(width % 2, 1);
        assert_eq!(width, s.boxes()[0].rect.h);
        Ok(())
    }

    #[test]
    fn zero_value_link_keeps_five_commands_at_zero_width() -> Result<(), String> {
        let s = chart("sankey\nA,B,0\n")?;
        assert_eq!(s.routes().len(), 1);
        assert_eq!(check_ribbon(&s, &s.routes()[0])?, 0);
        Ok(())
    }

    #[test]
    fn branching_link_faces_stay_inside_unequal_nodes() -> Result<(), String> {
        let s = chart("sankey\nA,B,3\nA,C,1\nB,D,3\nC,D,1\n")?;
        let widths = s
            .routes()
            .iter()
            .map(|r| check_ribbon(&s, r))
            .collect::<Result<Vec<_>, _>>()?;
        assert_eq!(widths.len(), 4);
        assert!(widths[0] > widths[1]);
        assert!(widths[2] > widths[3]);
        assert!(s.boxes()[0].rect.h > s.boxes()[1].rect.h);
        assert!(s.boxes()[1].rect.h > s.boxes()[2].rect.h);
        Ok(())
    }

    #[test]
    fn narrow_reversed_layout_keeps_ribbon_faces() -> Result<(), String> {
        let s = chart("---\nconfig:\n  sankey:\n    width: 5\n---\nsankey\nA,B,1\n")?;
        assert_eq!(s.routes().len(), 1);
        let route = &s.routes()[0];
        check_ribbon(&s, route)?;
        assert!(route.points[1].x < route.points[0].x);
        Ok(())
    }

    #[test]
    fn crowded_chain_labels_clear_nodes_and_keep_text() -> Result<(), String> {
        let stages = [
            "Supply",
            "Distribution and fulfilment network",
            "Shipping",
            "Regional markets",
            "Delivered",
        ];
        let mut chain = String::from("sankey\n");
        for pair in stages.windows(2) {
            chain.push_str(&format!("{},{},10\n", pair[0], pair[1]));
        }
        for width in [600, 120] {
            let s = chart(&format!(
                "---\nconfig:\n  sankey:\n    width: {width}\n---\n{chain}"
            ))?;
            assert_eq!(s.labels().len(), stages.len());
            for (label, name) in s.labels().iter().zip(stages) {
                assert_eq!(label.text, format!("{name}<br>10"));
                assert_eq!(label.lines.last().map(String::as_str), Some("10"));
                for node in s.boxes() {
                    let (a, b) = (label.rect, node.rect);
                    assert!(
                        a.x + a.w <= b.x
                            || b.x + b.w <= a.x
                            || a.y + a.h <= b.y
                            || b.y + b.h <= a.y,
                        "label {} overlaps node {}",
                        label.id,
                        node.id
                    );
                }
            }
        }
        Ok(())
    }
}
