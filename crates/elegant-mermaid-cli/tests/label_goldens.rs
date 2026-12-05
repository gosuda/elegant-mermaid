use std::ffi::OsStr;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_emd");
const MARK: &[u8] = "\u{fdd0}".as_bytes();
const FORMATS: [&[&str]; 4] = [
    &["-e", "svg"],
    &["-e", "svg", "--svg-text", "paths"],
    &["-e", "text", "--charset", "unicode"],
    &["-e", "text", "--charset", "ascii"],
];

fn label_sources() -> io::Result<Vec<PathBuf>> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../spec/golden/labels");
    let mut sources = Vec::new();
    for entry in fs::read_dir(&dir)? {
        let path = entry?.path();
        if path.extension() == Some(OsStr::new("mmd")) {
            sources.push(path);
        }
    }
    assert!(
        !sources.is_empty(),
        "no label golden cases in {}",
        dir.display()
    );
    sources.sort();
    Ok(sources)
}

fn rendered(output: Output, what: &str) -> Vec<u8> {
    assert!(
        output.status.success(),
        "{what}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

#[test]
fn label_escape_goldens_match_the_go_engine() -> io::Result<()> {
    for path in label_sources()? {
        let output = Command::new(BIN)
            .args(["render", "-e", "text", "--charset", "unicode"])
            .args(["--color", "never"])
            .arg(&path)
            .output()?;
        let got = rendered(output, &path.display().to_string());
        let want = fs::read(path.with_extension("txt"))?;
        assert_eq!(
            String::from_utf8_lossy(&got),
            String::from_utf8_lossy(&want),
            "{}",
            path.display()
        );
    }
    Ok(())
}

fn mark_at(output: &[u8]) -> Option<usize> {
    output.windows(MARK.len()).position(|window| window == MARK)
}

fn shows_no_mark(source: &str) -> bool {
    !source.contains('\u{fdd0}')
        && !source.to_ascii_lowercase().contains("fdd0")
        && !source.contains("64976")
}

fn standalone_leaks(path: &Path) -> io::Result<Vec<String>> {
    let mut leaks = Vec::new();
    for format in FORMATS {
        let what = format!("{} {}", path.display(), format.join(" "));
        let output = Command::new(BIN)
            .arg("render")
            .args(format)
            .args(["--color", "never"])
            .arg(path)
            .output()?;
        if let Some(at) = mark_at(&rendered(output, &what)) {
            leaks.push(format!("{what}: literal mark at byte {at}"));
        }
    }
    Ok(leaks)
}

struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn markdown_leaks(sources: &[PathBuf]) -> io::Result<Vec<String>> {
    let scratch =
        Scratch(std::env::temp_dir().join(format!("emd-label-marks-{}", std::process::id())));
    fs::create_dir(&scratch.0)?;
    let mut host = String::new();
    for path in sources {
        host.push_str("```mermaid\n");
        host.push_str(&fs::read_to_string(path)?);
        host.push_str("```\n");
    }
    fs::write(scratch.0.join("labels.md"), host)?;
    let output = Command::new(BIN)
        .current_dir(&scratch.0)
        .args(["render", "labels.md", "-o", "out.md", "-a", "assets"])
        .args(["--color", "never"])
        .output()?;
    rendered(output, "Markdown host");
    let mut outputs = vec![scratch.0.join("out.md")];
    for index in 1..=sources.len() {
        outputs.push(scratch.0.join(format!("assets/out-{index}.svg")));
    }
    let mut leaks = Vec::new();
    for path in outputs {
        if let Some(at) = mark_at(&fs::read(&path)?) {
            leaks.push(format!("{}: literal mark at byte {at}", path.display()));
        }
    }
    Ok(leaks)
}

/// Every label case shows no U+FDD0, so a U+FDD0 in any text-bearing output, standalone
/// or as a Markdown host, is a literal mark that skipped the styled-label reader. A PNG
/// holds no text chunk; it draws the scene text that the SVG output writes.
#[test]
fn label_marks_stay_out_of_every_output() -> io::Result<()> {
    let sources = label_sources()?;
    for path in &sources {
        assert!(
            shows_no_mark(&fs::read_to_string(path)?),
            "{} shows U+FDD0, so its output may hold one",
            path.display()
        );
    }
    let mut leaks = std::thread::scope(|scope| {
        let renders: Vec<_> = sources
            .iter()
            .map(|path| scope.spawn(move || standalone_leaks(path)))
            .collect();
        renders
            .into_iter()
            .map(|render| {
                render
                    .join()
                    .map_err(|_| io::Error::other("render thread panicked"))?
            })
            .collect::<io::Result<Vec<_>>>()
    })?
    .concat();
    leaks.extend(markdown_leaks(&sources)?);
    assert!(leaks.is_empty(), "{}", leaks.join("\n"));
    Ok(())
}
