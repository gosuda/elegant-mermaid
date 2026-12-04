//! The rule cases of `spec/golden/rules/<kind>/<rule>[.<variant>].mmd`: the
//! text output and the safe-fix result MUST equal the files that the Go test
//! `TestRuleCases` also reads, so both engines agree on every rule byte for
//! byte.

use std::fs;
use std::path::{Path, PathBuf};

use crate::diag::FixSafety;
use crate::options::LintConfig;

fn cases() -> Result<Vec<PathBuf>, String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../spec/golden/rules");
    let mut out = Vec::new();
    for kind in fs::read_dir(&root).map_err(|e| e.to_string())? {
        let kind = kind.map_err(|e| e.to_string())?.path();
        if !kind.is_dir() {
            continue;
        }
        for file in fs::read_dir(&kind).map_err(|e| e.to_string())? {
            let path = file.map_err(|e| e.to_string())?.path();
            if path.extension().is_some_and(|ext| ext == "mmd") {
                out.push(path);
            }
        }
    }
    out.sort();
    Ok(out)
}

#[test]
fn rule_cases_match_the_shared_expectations() -> Result<(), String> {
    let cases = cases()?;
    assert!(!cases.is_empty(), "no rule cases found");
    let config = LintConfig::default();
    for path in cases {
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .ok_or_else(|| format!("{} has no UTF-8 name", path.display()))?;
        let source = fs::read(&path).map_err(|e| e.to_string())?;
        let document = crate::document::parse_bytes(&source);
        let diagnostics = super::engine::lint_document(&document, &config);
        let mut text = String::new();
        super::format::text(&mut text, name, document.source(), &diagnostics, false);
        let want = fs::read_to_string(path.with_extension("text"))
            .map_err(|e| format!("{}: {e}", path.with_extension("text").display()))?;
        assert_eq!(text, want, "{}", path.display());
        let fixed = super::engine::apply_fixes(&source, &config, FixSafety::Safe);
        let want_fixed = fs::read_to_string(path.with_extension("fixed")).ok();
        let changed = fixed.text.as_bytes() != source.as_slice();
        assert_eq!(
            changed.then_some(fixed.text.as_str()),
            want_fixed.as_deref(),
            "{}: the .fixed file must hold the safe-fix result, and exist only when it differs",
            path.display()
        );
        let errors = super::engine::error_count(document.diagnostics());
        if changed && errors > 0 {
            let fixed_errors =
                super::engine::error_count(crate::document::parse(&fixed.text).diagnostics());
            assert!(
                fixed_errors < errors,
                "{}: a safe fix on a source with a syntax error must remove an error, not move it",
                path.display()
            );
        }
    }
    Ok(())
}
