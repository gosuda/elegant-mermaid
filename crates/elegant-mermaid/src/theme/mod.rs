pub mod colour;
pub mod contrast;
pub use colour::{
    Colour, ColourError, Delta, Hsl, adjust, darken, invert, lighten, mk_border_dark,
    mk_border_light,
};
pub use contrast::{contrast, is_dark, luminance};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Token {
    Background,
    Foreground,
    Line,
    Accent,
    Muted,
    Surface,
    Border,
    Series0,
    Series1,
    Series2,
    Series3,
    Series4,
    Series5,
    Series6,
    Series7,
    Series8,
    Series9,
    Series10,
    Series11,
    Error,
    Warning,
    Success,
}
impl Token {
    pub const ALL: [Self; 22] = [
        Self::Background,
        Self::Foreground,
        Self::Line,
        Self::Accent,
        Self::Muted,
        Self::Surface,
        Self::Border,
        Self::Series0,
        Self::Series1,
        Self::Series2,
        Self::Series3,
        Self::Series4,
        Self::Series5,
        Self::Series6,
        Self::Series7,
        Self::Series8,
        Self::Series9,
        Self::Series10,
        Self::Series11,
        Self::Error,
        Self::Warning,
        Self::Success,
    ];
    pub fn id(self) -> &'static str {
        [
            "bg", "fg", "line", "accent", "muted", "surface", "border", "series0", "series1",
            "series2", "series3", "series4", "series5", "series6", "series7", "series8", "series9",
            "series10", "series11", "error", "warning", "success",
        ][self as usize]
    }
}
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
#[error("unknown theme: {name}")]
pub struct UnknownThemeError {
    pub name: String,
}
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum ThemeError {
    #[error(transparent)]
    Unknown(#[from] UnknownThemeError),
    #[error(transparent)]
    Colour(#[from] ColourError),
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum TextChoice {
    #[default]
    Foreground,
    Background,
    Plate,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct FlowCenterline {
    pub(crate) path: crate::scene::PathItem,
    pub(crate) stroke: Colour,
    pub(crate) explicit: bool,
}

#[derive(Clone, Debug)]
pub struct Theme {
    name: &'static str,
    colours: [Colour; 22],
    strokes: [Token; 22],
    text: [TextChoice; 12],
    custom_variables: bool,
}
pub fn resolve(name: &str) -> Result<Theme, ThemeError> {
    let name = if name.is_empty() {
        "elegant-light"
    } else {
        name
    };
    let row = crate::r#gen::themes::THEMES
        .iter()
        .find(|row| row.name == name)
        .ok_or_else(|| UnknownThemeError {
            name: name.to_owned(),
        })?;
    let mut colours = [Colour::default(); 22];
    for token in Token::ALL {
        if let Some(value) = row.tokens.iter().find(|value| value.token == token.id()) {
            colours[token as usize] = Colour::parse_hex(value.value)?;
        }
    }
    Ok(Theme {
        name: row.name,
        colours,
        strokes: Token::ALL,
        text: [TextChoice::Foreground; 12],
        custom_variables: false,
    })
}

/// Apply explicit > document config > format default precedence, including
/// themeVariables derivation when no explicit theme overrides the document.
pub fn resolve_configured(
    explicit_theme: &str,
    doc_theme: &str,
    vars: &[(String, String)],
    default_theme: &str,
) -> Result<Theme, ThemeError> {
    if !explicit_theme.is_empty() {
        return resolve(explicit_theme);
    }
    let mut chosen = if default_theme.is_empty() {
        "elegant-light"
    } else {
        default_theme
    };
    if !vars.is_empty() {
        chosen = "base";
    }
    if !doc_theme.is_empty() {
        chosen = doc_theme;
    }
    let mut theme = resolve(chosen)?;
    if !vars.is_empty() {
        theme.apply_variables(vars);
    }
    Ok(theme)
}

pub fn names() -> Vec<&'static str> {
    crate::r#gen::themes::THEMES
        .iter()
        .map(|row| row.name)
        .collect()
}

fn rects_overlap(a: crate::geom::Rect, b: crate::geom::Rect) -> bool {
    if a.w <= 0 || a.h <= 0 || b.w <= 0 || b.h <= 0 {
        return false;
    }
    i64::from(a.x) < i64::from(b.x) + i64::from(b.w)
        && i64::from(b.x) < i64::from(a.x) + i64::from(a.w)
        && i64::from(a.y) < i64::from(b.y) + i64::from(b.h)
        && i64::from(b.y) < i64::from(a.y) + i64::from(a.h)
}

impl Theme {
    pub fn name(&self) -> &'static str {
        self.name
    }
    pub fn colour(&self, token: Token) -> Colour {
        self.colours[token as usize]
    }
    pub fn stroke(&self, token: Token) -> Token {
        if self.custom_variables {
            return self.strokes[token as usize];
        }
        if crate::r#gen::strokeok::STROKE_OK
            .iter()
            .any(|row| row.theme == self.name && row.token == token.id() && row.ok == 0)
        {
            Token::Line
        } else {
            token
        }
    }
    pub(crate) fn fill_token(&self, row: &crate::r#gen::styles::Style, series: u8) -> &'static str {
        if row.name == "series-flow" {
            let index = Token::Series0 as usize + usize::from(series % 12);
            self.stroke(Token::ALL[index]).id()
        } else {
            row.fill
        }
    }
    fn apply_variables(&mut self, vars: &[(String, String)]) {
        use std::collections::HashMap;
        let lookup: HashMap<&str, &str> = vars
            .iter()
            .map(|(key, value)| (key.as_str(), value.as_str()))
            .collect();
        let parse_opt = |key: &str| {
            lookup
                .get(key)
                .and_then(|value| Colour::parse_hex(value).ok())
        };
        let primary_override = parse_opt("primaryColor").is_some();
        let explicit_text =
            parse_opt("primaryTextColor").is_some() || parse_opt("nodeTextColor").is_some();

        let mut has_bg = false;
        if let Some(bg) = parse_opt("background") {
            self.colours[Token::Background as usize] = bg;
            has_bg = true;
        }
        let mut dark = is_dark(self.colours[Token::Background as usize]);
        let mut has_dark = false;
        if let Some(raw_dark) = lookup.get("darkMode") {
            match *raw_dark {
                "true" => {
                    dark = true;
                    has_dark = true;
                }
                "false" => {
                    dark = false;
                    has_dark = true;
                }
                _ => {}
            }
        }
        let mk_border = |colour: Colour| {
            if dark {
                mk_border_dark(colour)
            } else {
                mk_border_light(colour)
            }
        };

        if let Some(primary) = parse_opt("primaryColor") {
            self.colours[Token::Surface as usize] = primary;
            self.colours[Token::Border as usize] = mk_border(primary);
            self.colours[Token::Foreground as usize] = invert(primary);
        }
        if let Some(secondary) = parse_opt("secondaryColor") {
            self.colours[Token::Accent as usize] = mk_border(secondary);
        }
        if let Some(tertiary) = parse_opt("tertiaryColor") {
            self.colours[Token::Success as usize] = tertiary;
        }
        if (has_bg || has_dark) && self.name == "base" {
            self.colours[Token::Line as usize] = invert(self.colours[Token::Background as usize]);
        }

        for (key, token) in [
            ("mainBkg", Token::Surface),
            ("nodeBkg", Token::Surface),
            ("primaryTextColor", Token::Foreground),
            ("nodeTextColor", Token::Foreground),
            ("secondaryTextColor", Token::Muted),
            ("primaryBorderColor", Token::Border),
            ("nodeBorder", Token::Border),
            ("arrowheadColor", Token::Line),
            ("lineColor", Token::Line),
            ("secondaryBorderColor", Token::Accent),
            ("errorBkgColor", Token::Error),
            ("noteBkgColor", Token::Warning),
        ] {
            if let Some(colour) = parse_opt(key) {
                self.colours[token as usize] = colour;
            }
        }

        for i in 0..12usize {
            let token = Token::ALL[Token::Series0 as usize + i];
            if let Some(colour) = parse_opt(&format!("git{i}")) {
                self.colours[token as usize] = colour;
            }
            if let Some(colour) = parse_opt(&format!("cScale{i}")) {
                self.colours[token as usize] = colour;
            }
            if i == 11
                && let Some(colour) = parse_opt("cScale12")
                && parse_opt("cScale11").is_none()
            {
                self.colours[token as usize] = colour;
            }
            if let Some(colour) = parse_opt(&format!("pie{}", i + 1)) {
                self.colours[token as usize] = colour;
            }
        }

        self.correct_primary_text_contrast(primary_override, explicit_text);
        self.custom_variables = true;
        self.recompute_choices();
    }

    fn correct_primary_text_contrast(&mut self, primary_override: bool, explicit_text: bool) {
        if !primary_override || explicit_text {
            return;
        }
        let fill = self.colours[Token::Surface as usize];
        let text = self.colours[Token::Foreground as usize];
        if contrast(text, fill, 45) {
            return;
        }
        let y = luminance(fill) + 3277;
        self.colours[Token::Foreground as usize] = if y * y >= 3277 * (65536 + 3277) {
            Colour::default()
        } else {
            Colour {
                r: 255,
                g: 255,
                b: 255,
            }
        };
    }

    fn recompute_choices(&mut self) {
        let bg = self.colours[Token::Background as usize];
        let surface = self.colours[Token::Surface as usize];
        let fg = self.colours[Token::Foreground as usize];
        self.strokes = Token::ALL;
        for token in [
            Token::Error,
            Token::Warning,
            Token::Success,
            Token::Series0,
            Token::Series1,
            Token::Series2,
            Token::Series3,
            Token::Series4,
            Token::Series5,
            Token::Series6,
            Token::Series7,
            Token::Series8,
            Token::Series9,
            Token::Series10,
            Token::Series11,
        ] {
            let colour = self.colours[token as usize];
            if !contrast(colour, bg, 30) || !contrast(colour, surface, 30) {
                self.strokes[token as usize] = Token::Line;
            }
        }
        let y_fg = luminance(fg) + 3277;
        let y_bg = luminance(bg) + 3277;
        for i in 0..12usize {
            let fill = self.colours[Token::Series0 as usize + i];
            let y_fill = luminance(fill) + 3277;
            let fg_ok = contrast(fg, fill, 45);
            let bg_ok = contrast(bg, fill, 45);
            let num_fg = y_fg.max(y_fill);
            let den_fg = y_fg.min(y_fill);
            let num_bg = y_bg.max(y_fill);
            let den_bg = y_bg.min(y_fill);
            self.text[i] = if fg_ok && (!bg_ok || num_fg * den_bg > num_bg * den_fg) {
                TextChoice::Foreground
            } else if bg_ok && (!fg_ok || num_bg * den_fg > num_fg * den_bg) {
                TextChoice::Background
            } else {
                TextChoice::Plate
            };
        }
    }

    pub(crate) fn tint_plate(
        &self,
        group: &crate::scene::Group,
        item: &crate::scene::Item,
        bg: Colour,
    ) -> Option<crate::scene::Item> {
        use crate::scene::{GroupRole, Item, RectItem, Shape, ShapeStyle, TextStyle};
        let Item::Text(text) = item else {
            return None;
        };
        if !matches!(group.role, GroupRole::Node | GroupRole::Group) {
            return None;
        }
        let limit = group
            .items
            .iter()
            .position(|entry| std::ptr::eq(entry, item))
            .or_else(|| group.items.iter().position(|entry| entry == item))
            .unwrap_or(group.items.len());
        let shape = group
            .items
            .iter()
            .take(limit)
            .filter_map(|entry| match entry {
                Item::Rect(r)
                    if r.shape.style == ShapeStyle::SeriesTint
                        && rects_overlap(r.rect, text.rect) =>
                {
                    Some(r.shape)
                }
                Item::RoundRect(r)
                    if r.shape.style == ShapeStyle::SeriesTint
                        && rects_overlap(r.rect, text.rect) =>
                {
                    Some(r.shape)
                }
                _ => None,
            })
            .next_back()?;
        let token = match text.style {
            TextStyle::Text => Token::Foreground,
            TextStyle::TextMuted => Token::Muted,
            _ => return None,
        };
        let index = Token::Series0 as usize + usize::from(shape.series % 12);
        let tint = self.colours[index].tinted_over(bg);
        (!contrast(self.colour(token), tint, 45)).then_some(Item::Rect(RectItem {
            shape: Shape::plain(ShapeStyle::Plate),
            rect: text.rect,
        }))
    }
    pub(crate) fn flow_centerline(
        &self,
        item: &crate::scene::Item,
        bg: Colour,
    ) -> Option<FlowCenterline> {
        use crate::geom::Point;
        use crate::scene::{Item, PathCommand, PathItem, Shape, ShapeStyle, Width};
        let Item::Path(path) = item else {
            return None;
        };
        if path.shape.style != ShapeStyle::SeriesFlow {
            return None;
        }
        let Width::Units(width) = path.shape.width else {
            return None;
        };
        if width <= 0 {
            return None;
        }
        let [
            PathCommand::Move(a),
            PathCommand::Curve { c1, c2, to: b },
            PathCommand::Line(_),
            PathCommand::Curve { .. },
            PathCommand::Close,
        ] = path.commands.as_slice()
        else {
            return None;
        };
        let index = Token::Series0 as usize + usize::from(path.shape.series % 12);
        let stroke_tok = self.stroke(Token::ALL[index]);
        let ink = self.colour(stroke_tok);
        if contrast(ink.tinted_over(bg), bg, 30) {
            return None;
        }
        let (style, series, stroke, explicit) = if !contrast(ink, bg, 30) {
            let foreground = self.colour(Token::Foreground);
            if contrast(foreground, bg, 30) {
                (ShapeStyle::InkLine, 0, foreground, false)
            } else {
                let l = luminance(bg) + 3277;
                let fallback = if l * l >= 3277 * (65536 + 3277) {
                    Colour::default()
                } else {
                    Colour {
                        r: 255,
                        g: 255,
                        b: 255,
                    }
                };
                (ShapeStyle::InkLine, 0, fallback, true)
            }
        } else {
            (ShapeStyle::SeriesLine, path.shape.series, ink, false)
        };
        let half = i64::from(width).div_euclid(2);
        let shift = |pt: &Point| -> Option<Point> {
            let y = i32::try_from(i64::from(pt.y).checked_add(half)?).ok()?;
            Some(Point { x: pt.x, y })
        };
        Some(FlowCenterline {
            path: PathItem {
                shape: Shape::plain(style).with_series(series),
                commands: vec![
                    PathCommand::Move(shift(a)?),
                    PathCommand::Curve {
                        c1: shift(c1)?,
                        c2: shift(c2)?,
                        to: shift(b)?,
                    },
                ],
            },
            stroke,
            explicit,
        })
    }
    pub fn series_text(&self, index: u8) -> TextChoice {
        if self.custom_variables {
            return self.text[usize::from(index % 12)];
        }
        match crate::r#gen::seriestext::SERIES_TEXT
            .iter()
            .find(|row| row.theme == self.name && row.series == index % 12)
            .map(|row| row.choice)
        {
            Some(1) => TextChoice::Background,
            Some(2) => TextChoice::Plate,
            _ => TextChoice::Foreground,
        }
    }
}
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tint_plate_tests;
