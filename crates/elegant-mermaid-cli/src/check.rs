use crate::error::{CliError, UsageError};
use crate::{diagnostics, input, options, report};
use elegant_mermaid::{DiagramKind, diag, markdown, source::Span};
use std::path::{Component, Path, PathBuf};

struct Checked {
    source: String,
    kind: Option<DiagramKind>,
    diagnostics: Vec<diag::Diagnostic>,
}

pub(crate) fn markdown_host(path: &Path) -> bool {
    has_suffix(path, &[".md", ".markdown", ".mdx"])
}

fn mermaid_source(path: &Path) -> bool {
    has_suffix(path, &[".mmd", ".mermaid"])
}

fn has_suffix(path: &Path, suffixes: &[&str]) -> bool {
    path.file_name()
        .map(|name| name.to_string_lossy())
        .is_some_and(|name| {
            let lower = name.to_ascii_lowercase();
            suffixes.iter().any(|suffix| lower.ends_with(suffix))
        })
}

fn check_input(path: &Path, bytes: &[u8]) -> Checked {
    if !markdown_host(path) {
        let parsed = diagnostics::parse(bytes);
        return Checked {
            source: parsed.source,
            kind: parsed.kind,
            diagnostics: parsed.diagnostics,
        };
    }
    let (source, first_bad) = elegant_mermaid::source::repair_utf8(bytes);
    let mut checked = Checked {
        source: source.into_owned(),
        kind: None,
        diagnostics: Vec::new(),
    };
    if let Some(start) = first_bad {
        checked.diagnostics.push(diag::Diagnostic {
            code: "source/invalid-utf8",
            severity: diag::Severity::Error,
            message: format!("invalid UTF-8 at byte {start}"),
            span: Span {
                start,
                end: start + '\u{fffd}'.len_utf8(),
            },
            related: Vec::new(),
            help: "Save the source as UTF-8.".into(),
            fixes: Vec::new(),
        });
    }
    for block in markdown::blocks(checked.source.as_bytes()) {
        let parsed = diagnostics::parse(&block.source);
        for mut diagnostic in parsed.diagnostics {
            let map = |span: Span| Span {
                start: block.host_offset(span.start),
                end: block.host_offset(span.end),
            };
            diagnostic.span = map(diagnostic.span);
            for related in &mut diagnostic.related {
                related.span = map(related.span);
            }
            for fix in &mut diagnostic.fixes {
                for edit in &mut fix.edits {
                    edit.span = map(edit.span);
                }
            }
            checked.diagnostics.push(diagnostic);
        }
    }
    diag::sort(&mut checked.diagnostics);
    checked
}

pub fn run(args: &[String], environment: &crate::view::Environment) -> (String, String, i32) {
    match check(args, environment) {
        Ok(result) => result,
        Err(error) => (String::new(), format!("{error}\n"), 2),
    }
}
fn check(
    args: &[String],
    environment: &crate::view::Environment,
) -> Result<(String, String, i32), CliError> {
    let (o, paths) = options::parse("check", args)?;
    options::choice(
        &o.format,
        "--output-format",
        &["text", "json", "sarif", "github"],
    )?;
    options::choice(&o.color, "--color", &["auto", "always", "never"])?;
    let inputs = collect(&paths)?;
    if inputs.is_empty() {
        return Ok((String::new(), "no Mermaid files found in .\n".into(), 0));
    }
    let mut parsed = Vec::new();
    for input_path in &inputs {
        parsed.push(check_input(
            &input_path.open,
            &input::read_path(&input_path.open)?,
        ));
    }
    let failed = parsed
        .iter()
        .any(|p| diagnostics::has_errors(&p.diagnostics));
    let output = if o.format == "text" {
        inputs
            .iter()
            .zip(&parsed)
            .map(|(path, p)| {
                diagnostics::text(
                    input::label(&path.display),
                    &p.source,
                    &p.diagnostics,
                    options::colour(&o.color, environment),
                )
            })
            .collect()
    } else {
        machine(&o.format, &inputs, &parsed)
    };
    Ok((output, String::new(), i32::from(failed)))
}
fn machine(format: &str, paths: &[CollectedInput], parsed: &[Checked]) -> String {
    let files: Vec<report::File<'_>> = paths
        .iter()
        .zip(parsed)
        .map(|(input_path, p)| report::File {
            path: input::label(&input_path.display),
            kind: p.kind.map(DiagramKind::id),
            source: &p.source,
            diagnostics: &p.diagnostics,
        })
        .collect();
    match format {
        "json" => report::json(&files),
        "sarif" => report::sarif(&files),
        _ => report::github(&files),
    }
}
pub(crate) fn collect(paths: &[String]) -> Result<Vec<CollectedInput>, CliError> {
    if paths.iter().filter(|path| path.as_str() == "-").count() > 1 {
        return Err(UsageError::DuplicateStdin.into());
    }
    let implicit = paths.is_empty();
    let defaults = [String::from(".")];
    let roots = if implicit { &defaults[..] } else { paths };
    let mut inputs = Vec::new();
    for root in roots {
        let mut found = Vec::new();
        if root == "-" {
            found.push(InputPath {
                key: PathBuf::from(root),
                open: PathBuf::from(root),
                display: root.clone(),
            });
        } else {
            walk_input(Path::new(root), &mut found)?;
        }
        if found.is_empty() && !implicit {
            return Err(CliError::NoFiles { root: root.clone() });
        }
        inputs.extend(found);
    }
    let mut seen = std::collections::BTreeSet::new();
    let mut outputs = Vec::with_capacity(inputs.len());
    for input in inputs {
        if seen.insert(input.key) {
            outputs.push(CollectedInput {
                open: input.open,
                display: input.display,
            });
        }
    }
    outputs.sort_by(|left, right| left.display.cmp(&right.display));
    Ok(outputs)
}

pub(crate) struct CollectedInput {
    pub(crate) open: PathBuf,
    pub(crate) display: String,
}

struct InputPath {
    key: PathBuf,
    open: PathBuf,
    display: String,
}

fn eval_symlinks(path: &Path) -> Result<PathBuf, std::io::Error> {
    eval_symlinks_inner(path, 0)
}

fn eval_symlinks_inner(path: &Path, depth: usize) -> Result<PathBuf, std::io::Error> {
    if depth > 255 {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "EvalSymlinks: too many links",
        ));
    }
    let components: Vec<Component<'_>> = path.components().collect();
    let mut dest = PathBuf::new();
    for (index, component) in components.iter().enumerate() {
        match component {
            Component::Prefix(_) | Component::RootDir => dest.push(component.as_os_str()),
            Component::CurDir => {}
            Component::ParentDir => push_parent(&mut dest),
            Component::Normal(name) => {
                dest.push(name);
                let metadata = std::fs::symlink_metadata(&dest)?;
                if metadata.file_type().is_symlink() {
                    let link = std::fs::read_link(&dest)?;
                    let parent = dest.parent().unwrap_or(Path::new(""));
                    let mut next = parent.join(link);
                    for remaining in &components[index + 1..] {
                        push_component(&mut next, *remaining);
                    }
                    return eval_symlinks_inner(&next, depth + 1);
                }
                if !metadata.is_dir() && index + 1 < components.len() {
                    return Err(std::io::ErrorKind::NotADirectory.into());
                }
            }
        }
    }
    if dest.as_os_str().is_empty() {
        dest.push(".");
    }
    Ok(dest)
}

fn push_component(path: &mut PathBuf, component: Component<'_>) {
    match component {
        Component::Prefix(_) | Component::RootDir | Component::CurDir | Component::ParentDir => {
            path.push(component.as_os_str());
        }
        Component::Normal(name) => path.push(name),
    }
}

fn push_parent(path: &mut PathBuf) {
    if path
        .file_name()
        .is_some_and(|name| name != std::ffi::OsStr::new(".."))
    {
        path.pop();
    } else if !path.has_root() {
        path.push("..");
    }
}

fn display_path(path: &Path) -> String {
    let mut components = path.components();
    if matches!(components.next(), Some(Component::CurDir)) {
        let rest = components.as_path();
        if !rest.as_os_str().is_empty() {
            return rest.to_string_lossy().into_owned();
        }
    }
    path.to_string_lossy().into_owned()
}

fn walk_input(path: &Path, out: &mut Vec<InputPath>) -> Result<(), CliError> {
    let metadata = std::fs::symlink_metadata(path)
        .map_err(|e| input::read_error(&path.to_string_lossy(), e))?;
    if metadata.file_type().is_symlink() {
        return Ok(());
    }
    let resolved =
        eval_symlinks(path).map_err(|e| input::read_error(&path.to_string_lossy(), e))?;
    walk(&resolved, out)
}

fn walk(path: &Path, out: &mut Vec<InputPath>) -> Result<(), CliError> {
    let metadata = std::fs::symlink_metadata(path)
        .map_err(|e| input::read_error(&path.to_string_lossy(), e))?;
    if metadata.file_type().is_symlink() {
        return Ok(());
    }
    if metadata.is_dir() {
        return walk_dir(path, out);
    }
    let normalized = if cfg!(windows) {
        std::fs::canonicalize(path).map_err(|e| input::read_error(&path.to_string_lossy(), e))?
    } else {
        path.to_path_buf()
    };
    if markdown_host(&normalized) || mermaid_source(&normalized) {
        let key = if cfg!(windows) {
            normalized.clone()
        } else {
            std::fs::canonicalize(path)
                .map_err(|e| input::read_error(&path.to_string_lossy(), e))?
        };
        let display_source = if cfg!(windows) && normalized.file_name() != path.file_name() {
            normalized
                .file_name()
                .map(|name| path.with_file_name(name))
                .unwrap_or_else(|| path.to_path_buf())
        } else {
            path.to_path_buf()
        };
        out.push(InputPath {
            key,
            open: display_source.clone(),
            display: display_path(&display_source),
        });
    }
    Ok(())
}
fn walk_dir(path: &Path, out: &mut Vec<InputPath>) -> Result<(), CliError> {
    let entries =
        std::fs::read_dir(path).map_err(|e| input::read_error(&path.to_string_lossy(), e))?;
    let mut entries = entries
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| input::read_error(&path.to_string_lossy(), e))?;
    entries.sort_by_key(|entry| entry.file_name());
    for entry in entries {
        let name = entry.file_name();
        if entry.file_type()?.is_dir()
            && (name.to_string_lossy().starts_with('.')
                || name == "node_modules"
                || name == "target")
        {
            continue;
        }
        walk(&entry.path(), out)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static NEXT_DIR: AtomicUsize = AtomicUsize::new(0);

    fn temp_tree() -> Result<std::path::PathBuf, std::io::Error> {
        let id = NEXT_DIR.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("emd-check-operands-{}-{id}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir)?;
        Ok(dir)
    }

    fn environment() -> crate::view::Environment {
        crate::view::Environment {
            colorfgbg: String::new(),
            kitty_window_id: String::new(),
            term: String::new(),
            term_program: String::new(),
            auto_colour: false,
            file_auto_colour: false,
            depth: elegant_mermaid::cells::ColorMode::None,
        }
    }

    fn args(values: &[&str]) -> Vec<String> {
        values.iter().map(|v| (*v).to_owned()).collect()
    }

    fn displays(collected: &[CollectedInput]) -> Vec<String> {
        collected
            .iter()
            .map(|input| input.display.clone())
            .collect()
    }

    #[test]
    fn rejects_repeated_stdin_before_touching_writable_files() -> Result<(), std::io::Error> {
        let dir = temp_tree()?;
        let writable = dir.join("fixable.mmd");
        let original = "flowchart LR\n  A -> B\n";
        std::fs::write(&writable, original)?;
        let writable_str = writable.to_string_lossy().into_owned();
        let env = environment();

        let (out, err, code) = super::run(&args(&["-", "-"]), &env);
        assert_eq!(
            (code, out.as_str(), err.as_str()),
            (2, "", "stdin (-) may be given at most once\n")
        );

        let (out, err, code) = crate::lint::run(&args(&["--fix", "-", &writable_str, "-"]), &env);
        assert_eq!(
            (code, out.as_str(), err.as_str()),
            (2, "", "stdin (-) may be given at most once\n")
        );
        assert_eq!(std::fs::read_to_string(&writable)?, original);

        let _ = std::fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn deduplicates_overlapping_roots_and_discovers_bare_extensions() -> Result<(), std::io::Error>
    {
        let dir = temp_tree()?;
        let docs = dir.join("docs");
        let hidden = dir.join(".hidden");
        std::fs::create_dir_all(&docs)?;
        std::fs::create_dir_all(&hidden)?;
        std::fs::write(hidden.join("ignored.mmd"), "flowchart LR\n  A[broken\n")?;
        let body = "flowchart LR\n  A --> B\n";
        let first = docs.join("a.mmd");
        let twin = docs.join("copy.mmd");
        let bare_mmd = dir.join(".mmd");
        let bare_mermaid = dir.join(".mermaid");
        let bare_md = dir.join(".md");
        for file in [&first, &twin, &bare_mmd, &bare_mermaid] {
            std::fs::write(file, body)?;
        }
        std::fs::write(
            &bare_md,
            "# Title\n\n```mermaid\nflowchart LR\n  A --> B\n```\n",
        )?;

        let dir_str = dir.to_string_lossy().into_owned();
        let docs_str = docs.to_string_lossy().into_owned();
        let first_str = first.to_string_lossy().into_owned();
        let collected = collect(&args(&[&dir_str, &docs_str, &first_str, &first_str]))
            .map_err(std::io::Error::other)?;
        assert_eq!(collected.len(), 5);

        for bare in [&bare_mmd, &bare_mermaid, &bare_md] {
            let bare_str = bare.to_string_lossy().into_owned();
            let single = collect(&args(&[&bare_str])).map_err(std::io::Error::other)?;
            assert_eq!(single.len(), 1);
        }

        let _ = std::fs::remove_dir_all(&dir);
        Ok(())
    }
    fn relative_path(from: &Path, to: &Path) -> PathBuf {
        let from: Vec<_> = from.components().collect();
        let to: Vec<_> = to.components().collect();
        let common = from
            .iter()
            .zip(&to)
            .take_while(|(left, right)| left == right)
            .count();
        let mut relative = PathBuf::new();
        for _ in common..from.len() {
            relative.push("..");
        }
        for component in &to[common..] {
            relative.push(component.as_os_str());
        }
        relative
    }

    #[test]
    fn relative_sibling_scan_deduplicates_by_resolved_path() -> Result<(), std::io::Error> {
        let dir = temp_tree()?;
        let file = dir.join("a.mmd");
        std::fs::write(&file, "flowchart LR\n  A --> B\n")?;
        let cwd = std::fs::canonicalize(std::env::current_dir()?)?;
        let canonical_dir = std::fs::canonicalize(&dir)?;
        let relative_dir = relative_path(&cwd, &canonical_dir);
        assert!(relative_dir.is_relative());

        let root = relative_dir.to_string_lossy().into_owned();
        let absolute_file = file.to_string_lossy().into_owned();
        let collected = collect(&args(&[&root, &absolute_file])).map_err(std::io::Error::other)?;
        let want = relative_dir.join("a.mmd").to_string_lossy().into_owned();
        assert_eq!(displays(&collected), vec![want]);

        let _ = std::fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn nested_operand_deduplicates_across_sorted_outputs() -> Result<(), std::io::Error> {
        let cwd = std::env::current_dir()?;
        let id = NEXT_DIR.fetch_add(1, Ordering::Relaxed);
        let root_name = format!("zdedupe-{}-{id}", std::process::id());
        let root = cwd.join(&root_name);
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root)?;
        std::fs::write(root.join("a.mmd"), "flowchart LR\n  A --> B\n")?;
        let interposer_name = format!("0-check-dedupe-interposer-{}-{id}.mmd", std::process::id());
        let interposer = cwd.join(&interposer_name);
        std::fs::write(&interposer, "flowchart LR\n  C --> D\n")?;

        let absolute_file = root.join("a.mmd").to_string_lossy().into_owned();
        let collected = collect(&args(&[&root_name, &interposer_name, &absolute_file]))
            .map_err(std::io::Error::other)?;
        let want = Path::new(&root_name)
            .join("a.mmd")
            .to_string_lossy()
            .into_owned();
        let _ = std::fs::remove_dir_all(&root);
        let _ = std::fs::remove_file(&interposer);
        assert_eq!(displays(&collected), vec![interposer_name.clone(), want]);
        Ok(())
    }

    #[cfg(windows)]
    #[test]
    fn operand_casing_uses_on_disk_suffix_spelling() -> Result<(), std::io::Error> {
        let cwd = std::env::current_dir()?;
        let id = NEXT_DIR.fetch_add(1, Ordering::Relaxed);
        let root_name = format!("zcase-{}-{id}", std::process::id());
        let root = cwd.join(&root_name);
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root)?;
        std::fs::write(root.join("diagram.mmd"), "flowchart LR\n  A --> B\n")?;
        let operand = Path::new(&root_name)
            .join("diagram.MMD")
            .to_string_lossy()
            .into_owned();
        let collected = collect(&args(&[&operand])).map_err(std::io::Error::other)?;
        assert_eq!(collected.len(), 1);
        assert!(
            collected[0].display.ends_with("diagram.mmd"),
            "miscased operand must use the filesystem spelling, got {}",
            collected[0].display
        );
        assert!(
            Path::new(&collected[0].display).is_relative(),
            "the reported path must keep the relative operand shape, got {}",
            collected[0].display
        );
        assert!(
            !collected[0].display.starts_with(r"\\?\"),
            "the reported path must not be an extended-length device path, got {}",
            collected[0].display
        );

        let _ = std::fs::remove_dir_all(&root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn directory_scan_accepts_non_utf8_names_with_source_suffixes() -> Result<(), std::io::Error> {
        use std::os::unix::ffi::OsStringExt;

        let dir = temp_tree()?;
        let name = std::ffi::OsString::from_vec(vec![b'b', 0xff, b'.', b'm', b'm', b'd']);
        std::fs::write(dir.join(name), "flowchart LR\n  A --> B\n")?;
        let root = dir.to_string_lossy().into_owned();
        let collected = collect(&args(&[&root])).map_err(std::io::Error::other)?;
        assert_eq!(
            collected.len(),
            1,
            "non-UTF8 .mmd names must not be skipped"
        );

        let _ = std::fs::remove_dir_all(&dir);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn lint_fix_writes_the_discovered_non_utf8_path() -> Result<(), std::io::Error> {
        use std::os::unix::ffi::OsStringExt;

        let dir = temp_tree()?;
        let name = std::ffi::OsString::from_vec(vec![b'b', 0xff, b'.', b'm', b'm', b'd']);
        let actual = dir.join(&name);
        std::fs::write(&actual, "flowchart LR\n  A -> B\n")?;
        let lossy = actual.to_string_lossy().into_owned();
        std::fs::write(&lossy, "flowchart LR\n  C -> D\n")?;
        let root = dir.to_string_lossy().into_owned();

        let (stdout, stderr, code) =
            crate::lint::run(&args(&["--fix", "--no-config", &root]), &environment());
        assert_eq!((code, stdout.as_str(), stderr.as_str()), (0, "", ""));
        assert_eq!(
            std::fs::read_to_string(&actual)?,
            "flowchart LR\n  A --> B\n",
            "lint must rewrite the discovered non-UTF-8 file rather than its lossy spelling"
        );

        let _ = std::fs::remove_dir_all(&dir);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn resolves_parent_symlinks_before_cleaning() -> Result<(), std::io::Error> {
        let dir = temp_tree()?;
        let target = dir.join("target");
        let subdir = target.join("sub");
        std::fs::create_dir_all(&subdir)?;
        std::os::unix::fs::symlink(&subdir, dir.join("link"))?;
        let right = target.join("right.mmd");
        std::fs::write(&right, "flowchart LR\n  A --> B\n")?;
        std::fs::write(dir.join("right.mmd"), "flowchart LR\n  Wrong --> File\n")?;

        let operand = dir.join("link").join("..").join("right.mmd");
        let operand = operand.to_string_lossy().into_owned();
        let collected = collect(&args(&[&operand])).map_err(std::io::Error::other)?;
        assert_eq!(
            displays(&collected),
            vec![right.to_string_lossy().into_owned()],
            "the filesystem meaning of the operand must win over lexical cleanup"
        );

        let _ = std::fs::remove_dir_all(&dir);
        Ok(())
    }
}
