use super::{ConfigValue, EffectiveConfig, look_with, parse_text, parse_yaml_doc};
use crate::look::{Look, LookKind};

#[test]
fn options_config_overrides_document_look_and_rejects_bad_seed() {
    let base = Look {
        kind: LookKind::Neo,
        seed: 1,
    };
    assert_eq!(look_with(base, None), Ok(base));
    assert_eq!(
        look_with(base, Some("look: handDrawn\nhandDrawnSeed: 9\n")),
        Ok(Look {
            kind: LookKind::HandDrawn,
            seed: 9
        })
    );
    assert!(look_with(base, Some("handDrawnSeed: -3\n")).is_err());
    for config in ["fontFamily: 1\n", "maxEdges: -1\n", "maxTextSize: false\n"] {
        assert!(matches!(
            base.with_config(config),
            Err(crate::error::RenderError::InvalidConfig { errors: 1 })
        ));
    }
    assert!(parse_text("- a\n").is_err());
    assert!(parse_text("").is_ok());
    assert!(parse_text("null").is_err());
}

fn mapping(text: &str) -> ConfigValue {
    let parsed = parse_yaml_doc(text, 0, text.len());
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    parsed.value
}

#[test]
fn theme_variables_replace_across_layers() {
    let base = mapping("themeVariables: {lineColor: '#cc3311', textColor: '#111111'}\n");
    let partial = mapping("themeVariables: {lineColor: '#123456'}\n");
    let empty = mapping("themeVariables: {}\n");

    let (config, diagnostics) = EffectiveConfig::read(&[&base, &partial]);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert_eq!(
        config.theme_variables(),
        &[("lineColor".to_owned(), "#123456".to_owned())]
    );

    let (config, diagnostics) = EffectiveConfig::read(&[&base, &empty]);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert!(config.theme_variables().is_empty());
}
