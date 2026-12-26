package syntax

import (
	"strconv"

	"github.com/gosuda/elegant-mermaid/internal/diag"
	"github.com/gosuda/elegant-mermaid/internal/gen"
	"github.com/gosuda/elegant-mermaid/internal/source"
)

// EffectiveConfig contains the values read from general Mermaid config.
// Overlay returns a new value so a document can serve concurrent callers.
type EffectiveConfig struct {
	Look                  Look
	MaxTextSize, MaxEdges int32
	FontFamily            string
	FontSpan              source.Span
	Theme                 string
	ThemeVariables        [][2]string
	SiteDiagnostics       []diag.Diagnostic
}

func ReadEffectiveConfig(mappings ...ConfigValue) (EffectiveConfig, []diag.Diagnostic) {
	return (EffectiveConfig{MaxTextSize: 50000, MaxEdges: 500}).Overlay(mappings...)
}

func (config EffectiveConfig) Overlay(mappings ...ConfigValue) (EffectiveConfig, []diag.Diagnostic) {
	if len(config.ThemeVariables) > 0 {
		cloned := make([][2]string, len(config.ThemeVariables))
		copy(cloned, config.ThemeVariables)
		config.ThemeVariables = cloned
	}
	var diagnostics []diag.Diagnostic
	config.Look, diagnostics = config.Look.Overlay(mappings...)
	for _, mapping := range mappings {
		diagnostics = append(diagnostics, configKeyDiagnostics(mapping, configScope{})...)
		for _, entry := range mapping.Entries {
			if !config.apply(entry) {
				diagnostics = append(diagnostics, malformedConfigValue(entry))
			}
		}
	}
	diag.Sort(diagnostics)
	return config, diagnostics
}

func (config *EffectiveConfig) apply(entry ConfigEntry) bool {
	switch entry.Key {
	case "maxTextSize":
		return readConfigLimit(entry.Value, &config.MaxTextSize)
	case "maxEdges":
		return readConfigLimit(entry.Value, &config.MaxEdges)
	case "fontFamily":
		if entry.Value.Kind != ValueString {
			return false
		}
		config.FontFamily, config.FontSpan = entry.Value.Text, entry.KeySpan
	case "theme":
		if entry.Value.Kind != ValueString || !isKnownTheme(entry.Value.Text) {
			return false
		}
		config.Theme = entry.Value.Text
	case "themeVariables":
		return config.applyThemeVariables(entry.Value)
	}
	return true
}

func (config *EffectiveConfig) applyThemeVariables(value ConfigValue) bool {
	if value.Kind != ValueMapping {
		return false
	}
	replacement := make([][2]string, 0, len(value.Entries))
	for _, sub := range value.Entries {
		switch sub.Value.Kind {
		case ValueString, ValueInteger:
			setThemeVariable(&replacement, sub.Key, sub.Value.Text)
		case ValueBool:
			text := "false"
			if sub.Value.Bool {
				text = "true"
			}
			setThemeVariable(&replacement, sub.Key, text)
		}
	}
	config.ThemeVariables = replacement
	return true
}

func setThemeVariable(vars *[][2]string, key, value string) {
	for i := range *vars {
		if (*vars)[i][0] == key {
			(*vars)[i][1] = value
			return
		}
	}
	*vars = append(*vars, [2]string{key, value})
}

func isKnownTheme(name string) bool {
	if name == "" {
		return false
	}
	for _, row := range gen.Themes {
		if row.Name == name {
			return true
		}
	}
	return false
}

func readConfigLimit(value ConfigValue, limit *int32) bool {
	if value.Kind != ValueInteger {
		return false
	}
	number, err := strconv.ParseInt(value.Text, 10, 32)
	if err != nil || number < 0 {
		return false
	}
	*limit = int32(number)
	return true
}
