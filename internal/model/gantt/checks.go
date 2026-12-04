package gantt

import "github.com/gosuda/elegant-mermaid/internal/civil"

// DateFormatText returns the final dateFormat as the date parsers read it;
// it is empty when no dateFormat statement sets one.
func (m *Model) DateFormatText() string { return trim(m.DateFormat) }

// ForeignDate reports whether text is a date that the final dateFormat does
// not read: strict parsing rejects it and the Date fallback of gantt-32
// accepts it.
func (m *Model) ForeignDate(text string) bool {
	if _, ok := parseStrict(text, m.DateFormatText()); ok {
		return false
	}
	_, ok := fallbackSeconds(text)
	return ok
}

// ClockFormat reports whether the final dateFormat can read a time of day.
func (m *Model) ClockFormat() bool { return readsClock(m.DateFormatText()) }

// DurationUnit returns the unit of text when gantt-34 reads it as a duration.
func DurationUnit(text string) (string, bool) {
	_, unit, ok := parseDuration(text)
	return unit, ok
}

// ExcludeSelectsNoDay reports whether an excludes token removes no day:
// it is not weekends, a lowercase English weekday name, a YYYY-MM-DD date,
// or a date in the final dateFormat.
func (m *Model) ExcludeSelectsNoDay(token string) bool {
	if _, weekday := civil.WeekdayIndex(token); token == "weekends" || weekday {
		return false
	}
	return m.IncludeSelectsNoDay(token)
}

// IncludeSelectsNoDay reports whether an includes token keeps no day: it is
// not a YYYY-MM-DD date or a date in the final dateFormat.
func (m *Model) IncludeSelectsNoDay(token string) bool {
	if isoDay(token) {
		return false
	}
	_, ok := parseStrict(token, m.DateFormatText())
	return !ok
}

func isoDay(token string) bool {
	if len(token) != len(dateOnlyFormat) || token[4] != '-' || token[7] != '-' {
		return false
	}
	year, month, day := token[:4], token[5:7], token[8:]
	if !allDigits(year) || !allDigits(month) || !allDigits(day) {
		return false
	}
	y, mo, d := decimalValue(year), decimalValue(month), decimalValue(day)
	return mo >= 1 && mo <= 12 && d >= 1 && d <= civil.DaysInMonth(y, mo)
}

func decimalValue(digits string) int64 {
	var n int64
	for i := range len(digits) {
		n = n*10 + int64(digits[i]-'0')
	}
	return n
}
