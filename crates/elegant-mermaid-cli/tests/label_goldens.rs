use std::ffi::OsStr;
use std::fs;
use std::io;
use std::path::Path;
use std::process::Command;

const BIN: &str = env!("CARGO_BIN_EXE_emd");

#[test]
fn label_escape_goldens_match_the_go_engine() -> io::Result<()> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../spec/golden/labels");
    let mut cases = 0;
    for entry in fs::read_dir(&dir)? {
        let path = entry?.path();
        if path.extension() != Some(OsStr::new("mmd")) {
            continue;
        }
        let output = Command::new(BIN)
            .args([
                "render",
                "-e",
                "text",
                "--charset",
                "unicode",
                "--color",
                "never",
            ])
            .arg(&path)
            .output()?;
        assert!(
            output.status.success(),
            "{}: {}",
            path.display(),
            String::from_utf8_lossy(&output.stderr)
        );
        let want = fs::read(path.with_extension("txt"))?;
        assert_eq!(
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&want),
            "{}",
            path.display()
        );
        cases += 1;
    }
    assert!(cases > 0, "no label golden cases in {}", dir.display());
    Ok(())
}
