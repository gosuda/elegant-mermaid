//! Read-only questions the lint rules ask about a resolved gantt model.
//! `internal/model/gantt/checks.go` is the Go twin.

use super::dayjs::{parse_strict, reads_clock};
use super::duration::parse_duration;
use super::fallback::fallback_seconds;
use super::{Model, trim};
use crate::civil;

const ISO_DAY_LEN: usize = "0000-00-00".len();

impl Model {
    /// The final dateFormat as the date parsers read it; empty when no
    /// dateFormat statement sets one.
    pub fn date_format_text(&self) -> &str {
        trim(&self.date_format)
    }

    /// Whether the text is a date that the final dateFormat does not read:
    /// strict parsing rejects it and the Date fallback of gantt-32 accepts
    /// it.
    pub fn foreign_date(&self, text: &str) -> bool {
        parse_strict(text, self.date_format_text()).is_none() && fallback_seconds(text).is_some()
    }

    /// Whether the final dateFormat can read a time of day.
    pub fn clock_format(&self) -> bool {
        reads_clock(self.date_format_text())
    }

    /// Whether an excludes token removes no day: it is not weekends, a
    /// lowercase English weekday name, a YYYY-MM-DD date, or a date in the
    /// final dateFormat.
    pub fn exclude_selects_no_day(&self, token: &str) -> bool {
        token != "weekends"
            && civil::weekday_index(token).is_none()
            && self.include_selects_no_day(token)
    }

    /// Whether an includes token keeps no day: it is not a YYYY-MM-DD date
    /// or a date in the final dateFormat.
    pub fn include_selects_no_day(&self, token: &str) -> bool {
        !iso_day(token) && parse_strict(token, self.date_format_text()).is_none()
    }
}

/// The unit of the text when gantt-34 reads it as a duration.
pub fn duration_unit(text: &str) -> Option<&'static str> {
    parse_duration(text).map(|(_, unit)| unit)
}

fn iso_day(token: &str) -> bool {
    let b = token.as_bytes();
    if b.len() != ISO_DAY_LEN || b.get(4) != Some(&b'-') || b.get(7) != Some(&b'-') {
        return false;
    }
    let field = |range: std::ops::Range<usize>| {
        let digits = b.get(range)?;
        digits.iter().all(u8::is_ascii_digit).then(|| {
            digits
                .iter()
                .fold(0_i64, |n, &c| n * 10 + i64::from(c - b'0'))
        })
    };
    let (Some(y), Some(m), Some(d)) = (field(0..4), field(5..7), field(8..10)) else {
        return false;
    };
    (1..=12).contains(&m) && d >= 1 && d <= civil::days_in_month(y, m)
}
