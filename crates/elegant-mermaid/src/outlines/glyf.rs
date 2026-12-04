//! TrueType glyph outlines in font units, built point for point the way
//! `golang.org/x/image/font/sfnt` builds them, so that both engines draw the
//! same contours.
//!
//! A contour starts at its first on-curve point, or at the midpoint of its first
//! two points when both are off-curve. The implied on-curve point between two
//! off-curve points is their midpoint, each coordinate sum divided by 2 and
//! truncated toward zero. Every contour ends with an explicit segment back to its
//! start, and a `close` comes before each `move` but the first and after the last
//! segment, as the Go SVG writer closes subpaths. A composite glyph computes the
//! midpoints of each component in the coordinates of that component, then moves
//! the component by its offset and its 2.14 transform with the rounding of sfnt.

use super::Command;
use skrifa::{
    GlyphId,
    raw::{
        FontRef, TableProvider,
        tables::{
            glyf::{
                Anchor, CompositeGlyph, CompositeGlyphFlags, CurvePoint, Glyf, Glyph, SimpleGlyph,
                Transform,
            },
            loca::Loca,
        },
        types::F2Dot14,
    },
};

const MAX_COMPOSITE_DEPTH: u32 = 8;
const MAX_COMPONENT_STACK: usize = 64;

type Point = (i32, i32);

pub(crate) struct GlyphTable<'a> {
    glyf: Glyf<'a>,
    loca: Loca<'a>,
}

impl<'a> GlyphTable<'a> {
    pub(crate) fn new(font: &FontRef<'a>) -> Option<Self> {
        Some(Self {
            glyf: font.glyf().ok()?,
            loca: font.loca(None).ok()?,
        })
    }

    /// The outline of glyph `id`, or `None` where sfnt fails to load it.
    pub(crate) fn commands(&self, id: GlyphId) -> Option<Vec<Command>> {
        let mut segments = Vec::new();
        self.append(&mut segments, id, 0, 0)?;
        Some(closed(&segments))
    }

    fn append(&self, out: &mut Vec<Command>, id: GlyphId, depth: u32, stack: usize) -> Option<()> {
        match self.loca.get(id, &self.glyf)?.into_glyph() {
            None => Some(()),
            Some(Glyph::Simple(glyph)) => append_simple(out, &glyph),
            Some(Glyph::Composite(glyph)) => self.append_composite(out, &glyph, depth, stack),
        }
    }

    fn append_composite(
        &self,
        out: &mut Vec<Command>,
        glyph: &CompositeGlyph<'_>,
        depth: u32,
        stack: usize,
    ) -> Option<()> {
        let depth = depth + 1;
        if depth == MAX_COMPOSITE_DEPTH || glyph.number_of_contours() != -1 {
            return None;
        }
        let components: Vec<_> = glyph.components().collect();
        let top = stack + components.len();
        let truncated = components
            .last()
            .is_none_or(|last| last.flags.contains(CompositeGlyphFlags::MORE_COMPONENTS));
        if truncated || top > MAX_COMPONENT_STACK {
            return None;
        }
        for component in components {
            let Anchor::Offset { x, y } = component.anchor else {
                return None;
            };
            let base = out.len();
            self.append(out, component.glyph, depth, top)?;
            let offset = (i32::from(x), i32::from(y));
            for command in &mut out[base..] {
                *command = map_points(*command, |p| transform(component.transform, offset, p))?;
            }
        }
        Some(())
    }
}

fn append_simple(out: &mut Vec<Command>, glyph: &SimpleGlyph<'_>) -> Option<()> {
    let ends = glyph.end_pts_of_contours();
    let points: Vec<CurvePoint> = glyph.points().collect();
    let count = ends.last().map_or(0, |end| usize::from(end.get()) + 1);
    if points.len() != count {
        return None;
    }
    let mut start = 0;
    for end in ends {
        let end = usize::from(end.get());
        if end < start {
            return None;
        }
        Contour::default().walk(out, points.get(start..=end)?);
        start = end + 1;
    }
    Some(())
}

#[derive(Default)]
struct Contour {
    first_on: Option<Point>,
    first_off: Option<Point>,
    last_off: Option<Point>,
}

impl Contour {
    fn walk(mut self, out: &mut Vec<Command>, points: &[CurvePoint]) {
        for point in points {
            let p = (i32::from(point.x), i32::from(point.y));
            if let Some(command) = self.step(p, point.on_curve) {
                out.push(command);
            }
        }
        self.close(out);
    }

    fn step(&mut self, p: Point, on: bool) -> Option<Command> {
        match (self.first_on, self.last_off) {
            (None, _) => self.open(p, on),
            (Some(_), None) if on => Some(line(p)),
            (Some(_), Some(c)) if on => {
                self.last_off = None;
                Some(quad(c, p))
            }
            (Some(_), None) => {
                self.last_off = Some(p);
                None
            }
            (Some(_), Some(c)) => {
                self.last_off = Some(p);
                Some(quad(c, midpoint(c, p)))
            }
        }
    }

    fn open(&mut self, p: Point, on: bool) -> Option<Command> {
        if on {
            self.first_on = Some(p);
            return Some(Command::Move(p.0, p.1));
        }
        let Some(first) = self.first_off else {
            self.first_off = Some(p);
            return None;
        };
        let start = midpoint(first, p);
        self.first_on = Some(start);
        self.last_off = Some(p);
        Some(Command::Move(start.0, start.1))
    }

    fn close(self, out: &mut Vec<Command>) {
        let start = self.first_on.unwrap_or_default();
        match (self.first_off, self.last_off) {
            (Some(first), Some(last)) => {
                out.push(quad(last, midpoint(last, first)));
                out.push(quad(first, start));
            }
            (Some(c), None) | (None, Some(c)) => out.push(quad(c, start)),
            (None, None) => out.push(line(start)),
        }
    }
}

fn midpoint(p: Point, q: Point) -> Point {
    ((p.0 + q.0) / 2, (p.1 + q.1) / 2)
}

fn line(p: Point) -> Command {
    Command::Line(p.0, p.1)
}

fn quad(c: Point, p: Point) -> Command {
    Command::Quad(c.0, c.1, p.0, p.1)
}

fn map_points(command: Command, f: impl Fn(Point) -> Option<Point>) -> Option<Command> {
    Some(match command {
        Command::Move(x, y) => {
            let p = f((x, y))?;
            Command::Move(p.0, p.1)
        }
        Command::Line(x, y) => line(f((x, y))?),
        Command::Quad(cx, cy, x, y) => quad(f((cx, cy))?, f((x, y))?),
        Command::Close => Command::Close,
    })
}

fn transform(t: Transform, (dx, dy): Point, (x, y): Point) -> Option<Point> {
    let term = |v: i32, factor: F2Dot14| {
        i32::try_from((i64::from(v) * i64::from(factor.to_bits()) + (1 << 13)) >> 14).ok()
    };
    Some((
        dx + term(x, t.xx)? + term(y, t.xy)?,
        dy + term(x, t.yx)? + term(y, t.yy)?,
    ))
}

fn closed(segments: &[Command]) -> Vec<Command> {
    let moves = segments
        .iter()
        .filter(|segment| matches!(segment, Command::Move(..)))
        .count();
    let mut out = Vec::with_capacity(segments.len() + moves + 1);
    for (i, segment) in segments.iter().enumerate() {
        if i > 0 && matches!(segment, Command::Move(..)) {
            out.push(Command::Close);
        }
        out.push(*segment);
    }
    if !segments.is_empty() {
        out.push(Command::Close);
    }
    out
}
