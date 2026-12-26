use quanta::Instant;
use std::{
    ffi::OsString,
    fs,
    io::{self, Read, Write},
    path::{Path, PathBuf},
    process::{Child, Command, ExitStatus, Stdio},
    sync::{
        atomic::{AtomicU64, Ordering},
        mpsc,
    },
    thread::{self, JoinHandle},
    time::Duration,
};

static NEXT: AtomicU64 = AtomicU64::new(0);

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> io::Result<Self> {
        let root = std::env::temp_dir().join(format!(
            "emd-view-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&root)?;
        Ok(Self(root))
    }
    fn write(&self, name: &str, text: &str) -> io::Result<PathBuf> {
        let path = self.0.join(name);
        fs::write(&path, text)?;
        Ok(path)
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct Running {
    child: Child,
    output: Option<mpsc::Receiver<Vec<u8>>>,
    reader: Option<JoinHandle<io::Result<()>>>,
}
impl Running {
    fn spawn(command: &mut Command) -> io::Result<Self> {
        let mut child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()?;
        let mut stdout = child
            .stdout
            .take()
            .ok_or_else(|| io::Error::other("missing stdout"))?;
        let (tx, rx) = mpsc::sync_channel(64);
        let reader = thread::spawn(move || {
            let mut bytes = [0; 4096];
            loop {
                let length = stdout.read(&mut bytes)?;
                if length == 0 || tx.send(bytes[..length].to_vec()).is_err() {
                    return Ok(());
                }
            }
        });
        Ok(Self {
            child,
            output: Some(rx),
            reader: Some(reader),
        })
    }
    fn receiver(&self) -> io::Result<&mpsc::Receiver<Vec<u8>>> {
        self.output
            .as_ref()
            .ok_or_else(|| io::Error::other("output closed"))
    }
    fn await_text(&self, needle: &str) -> io::Result<()> {
        let deadline = Instant::now() + Duration::from_secs(10);
        let mut bytes = Vec::new();
        while Instant::now() < deadline {
            let chunk = self
                .receiver()?
                .recv_timeout(deadline.saturating_duration_since(Instant::now()))
                .map_err(|error| {
                    io::Error::other(format!(
                        "waiting for {needle}: {error}; output {}",
                        String::from_utf8_lossy(&bytes)
                    ))
                })?;
            bytes.extend(chunk);
            if bytes
                .windows(needle.len())
                .any(|window| window == needle.as_bytes())
            {
                return Ok(());
            }
            if bytes.len() > 65536 {
                bytes.drain(..bytes.len() - 4096);
            }
        }
        Err(io::Error::other(format!("timed out waiting for {needle}")))
    }
    fn exit(&mut self) -> io::Result<ExitStatus> {
        let deadline = Instant::now() + Duration::from_secs(10);
        loop {
            if let Some(status) = self.child.try_wait()? {
                return Ok(status);
            }
            if Instant::now() >= deadline {
                return Err(io::Error::other("viewer did not exit within 10 seconds"));
            }
            if let Some(output) = &self.output {
                while output.try_recv().is_ok() {}
            }
            thread::sleep(Duration::from_millis(5));
        }
    }
    fn collect(&mut self) -> io::Result<Vec<u8>> {
        let deadline = Instant::now() + Duration::from_secs(10);
        let mut bytes = Vec::new();
        loop {
            match self.receiver()?.recv_timeout(Duration::from_millis(5)) {
                Ok(chunk) => bytes.extend(chunk),
                Err(mpsc::RecvTimeoutError::Disconnected) => break,
                Err(mpsc::RecvTimeoutError::Timeout) => {}
            }
            if Instant::now() >= deadline {
                return Err(io::Error::other("script replay exceeded 10 seconds"));
            }
        }
        let status = self.exit()?;
        if !status.success() {
            return Err(io::Error::other(format!("viewer exited with {status}")));
        }
        Ok(bytes)
    }
}

fn terminate_descendants(pid: u32) {
    let children =
        fs::read_to_string(format!("/proc/{pid}/task/{pid}/children")).unwrap_or_default();
    for child in children
        .split_whitespace()
        .filter_map(|value| value.parse::<u32>().ok())
    {
        terminate_descendants(child);
        let _ = Command::new("kill")
            .args(["-KILL", &child.to_string()])
            .status();
    }
}
impl Drop for Running {
    fn drop(&mut self) {
        self.output.take();
        self.child.stdin.take();
        if matches!(self.child.try_wait(), Ok(None)) {
            terminate_descendants(self.child.id());
            let _ = self.child.kill();
        }
        let _ = self.child.wait();
        if let Some(reader) = self.reader.take() {
            let _ = reader.join();
        }
    }
}

fn binary() -> OsString {
    std::env::var_os("EMD_BIN").unwrap_or_else(|| OsString::from(env!("CARGO_BIN_EXE_emd")))
}

fn await_output(process: &Running, needle: &str) -> io::Result<Vec<u8>> {
    let deadline = Instant::now() + Duration::from_secs(10);
    let mut bytes = Vec::new();
    while Instant::now() < deadline {
        let chunk = process
            .receiver()?
            .recv_timeout(deadline.saturating_duration_since(Instant::now()))
            .map_err(|error| {
                io::Error::other(format!(
                    "waiting for {}: {}; output {}",
                    needle,
                    error,
                    String::from_utf8_lossy(&bytes)
                ))
            })?;
        bytes.extend(chunk);
        if bytes
            .windows(needle.len())
            .any(|window| window == needle.as_bytes())
        {
            return Ok(bytes);
        }
        if bytes.len() > 65536 {
            bytes.drain(..bytes.len() - 4096);
        }
    }
    Err(io::Error::other(format!(
        "timed out waiting for {}",
        needle
    )))
}

fn await_frame(process: &Running, needle: &[u8]) -> io::Result<Vec<u8>> {
    let deadline = Instant::now() + Duration::from_secs(10);
    let mut bytes = Vec::new();
    while Instant::now() < deadline {
        let chunk = process
            .receiver()?
            .recv_timeout(deadline.saturating_duration_since(Instant::now()))
            .map_err(|error| {
                io::Error::other(format!(
                    "waiting for {}: {}; output {}",
                    String::from_utf8_lossy(needle),
                    error,
                    String::from_utf8_lossy(&bytes)
                ))
            })?;
        bytes.extend(chunk);
        let needle_start = if needle.is_empty() {
            Some(0)
        } else {
            bytes
                .windows(needle.len())
                .position(|window| window == needle)
        };
        if let Some(needle_start) = needle_start {
            let after_needle = needle_start + needle.len();
            if let Some(help_offset) = bytes[after_needle..]
                .windows(b"? help".len())
                .position(|window| window == b"? help")
            {
                let help_end = after_needle + help_offset + b"? help".len();
                let frame_start = bytes[..needle_start]
                    .windows(3)
                    .rposition(|window| window == b"\x1b[H")
                    .map(|start| start + 3)
                    .unwrap_or(0);
                return Ok(bytes[frame_start..help_end].to_vec());
            }
        }
        if bytes.len() > 65536 && needle_start.is_none() {
            bytes.drain(..bytes.len() - 16384);
        }
    }
    Err(io::Error::other(format!(
        "timed out waiting for {}; output {}",
        String::from_utf8_lossy(needle),
        String::from_utf8_lossy(&bytes)
    )))
}

fn error_sgr(output: &[u8]) -> Option<Vec<u8>> {
    const PREFIX: &[u8] = b"\x1b[38;2;";
    let start = output
        .windows(PREFIX.len())
        .position(|window| window == PREFIX)?;
    let end = output[start..]
        .iter()
        .position(|&byte| byte == b'm')
        .map(|offset| start + offset)?;
    Some(output[start..=end].to_vec())
}

fn stroke_colours(output: &[u8]) -> Vec<(Vec<u8>, char)> {
    let text = String::from_utf8_lossy(output);
    let mut pairs = Vec::new();
    let mut current: Vec<u8> = Vec::new();
    let mut chars = text.chars();
    while let Some(ch) = chars.next() {
        if ch == '\u{1b}' {
            current.clear();
            if chars.next() == Some('[') {
                let mut params = String::new();
                for next in chars.by_ref() {
                    if ('\u{40}'..='\u{7e}').contains(&next) {
                        if next == 'm' {
                            current = format!("\u{1b}[{params}m").into_bytes();
                        }
                        break;
                    }
                    params.push(next);
                }
            }
            continue;
        }
        if current.starts_with(b"\x1b[38;2;")
            && matches!(
                ch,
                '\u{2190}'..='\u{21ff}'
                    | '\u{2500}'..='\u{259f}'
                    | '\u{25a0}'..='\u{25ff}'
                    | '\u{2800}'..='\u{28ff}'
            )
        {
            let pair = (current.clone(), ch);
            if !pairs.contains(&pair) {
                pairs.push(pair);
            }
        }
    }
    pairs
}

#[test]
fn view_pty() -> io::Result<()> {
    let scratch = Scratch::new()?;
    let source = scratch.write("a.mmd", "flowchart LR\n  A[alpha] --> B\n")?;
    let executable = fs::canonicalize(binary())?;
    let mut process = Running::spawn(Command::new("script")
        .args(["-q", "-e", "-f", "-c", "stty cols 80 rows 24; exec \"$EMD_BIN\" view --graphics cells --color never \"$FILE\"", "/dev/null"])
        .env("EMD_BIN", executable).env("FILE", &source))?;
    process.await_text("alpha")?;
    while process.receiver()?.try_recv().is_ok() {}
    let changed = Instant::now();
    fs::write(&source, "flowchart LR\n  A[beta] --> B\n")?;
    fs::write(&source, "flowchart LR\n  A[gamma] --> B\n")?;
    assert!(
        changed.elapsed() < Duration::from_millis(50),
        "file writes did not exercise the 50 ms coalescing window"
    );
    process.await_text("gamma")?;
    let quitting = Instant::now();
    process
        .child
        .stdin
        .as_mut()
        .ok_or_else(|| io::Error::other("missing pty input"))?
        .write_all(b"q")?;
    let final_output = process.collect()?;
    assert!(
        quitting.elapsed() < Duration::from_secs(10),
        "view_pty: expected {} to hold (observed false)",
        stringify!(quitting.elapsed() < Duration::from_secs(10))
    );
    assert!(
        final_output.windows(6).any(|bytes| bytes == b"\x1b[?25h"),
        "view_pty: expected {} to hold (observed false)",
        stringify!(final_output.windows(6).any(|bytes| bytes == b"\x1b[?25h"))
    );
    assert!(
        final_output.windows(8).any(|bytes| bytes == b"\x1b[?1049l"),
        "view_pty: expected {} to hold (observed false)",
        stringify!(final_output.windows(8).any(|bytes| bytes == b"\x1b[?1049l"))
    );
    Ok(())
}

#[test]
fn view_uses_render_background_rules() -> io::Result<()> {
    let scratch = Scratch::new()?;
    let source = scratch.write("bad.mmd", "not a diagram\n")?;
    let executable = fs::canonicalize(binary())?;
    let run = |colorfgbg: Option<&str>, theme: Option<&str>| -> io::Result<Vec<u8>> {
        let command_line = format!(
            "stty cols 80 rows 24; exec \"$EMD_BIN\" view --graphics cells --color always{} \"$FILE\"",
            theme.map(|t| format!(" -t {t}")).unwrap_or_default()
        );
        let mut command = Command::new("script");
        command
            .args(["-q", "-e", "-f", "-c", command_line.as_str(), "/dev/null"])
            .env("EMD_BIN", &executable)
            .env("FILE", &source)
            .env("COLORTERM", "truecolor")
            .env("TERM", "xterm-256color")
            .env_remove("NO_COLOR");
        match colorfgbg {
            Some(value) => {
                command.env("COLORFGBG", value);
            }
            None => {
                command.env_remove("COLORFGBG");
            }
        }
        let mut process = Running::spawn(&mut command)?;
        let mut output = await_output(&process, "error ")?;
        process
            .child
            .stdin
            .as_mut()
            .ok_or_else(|| io::Error::other("missing pty input"))?
            .write_all(b"q")?;
        output.extend(process.collect()?);
        Ok(output)
    };

    let ink = |background, theme| {
        let output = run(background, theme)?;
        error_sgr(&output).ok_or_else(|| io::Error::other("error has no truecolor foreground"))
    };
    let light = ink(None, Some("elegant-light"))?;
    let dark = ink(None, Some("elegant-dark"))?;
    assert_ne!(light, dark);
    for malformed in ["x;8", "8", "+1;8", "256;8", "1;;0"] {
        assert_eq!(ink(Some(malformed), None)?, light, "{malformed}");
    }
    assert_eq!(ink(Some("0;8"), None)?, dark);
    assert_eq!(ink(Some("0;8"), Some("elegant-light"))?, light);
    assert_eq!(ink(Some("x;8"), Some("elegant-dark"))?, dark);
    Ok(())
}

#[test]
fn view_pty_stroke_colours_survive_pan_and_theme_change() -> io::Result<()> {
    let scratch = Scratch::new()?;
    let source = scratch.write(
        "chain.mmd",
        "flowchart LR\n  A[startnode] --> B[bravo] --> C[charlie] --> D[delta] --> E[echo] --> F[foxtrot] --> G[golf] --> H[hotel] --> I[india] --> J[julietend]\n",
    )?;
    let executable = fs::canonicalize(binary())?;
    let render_strokes = |theme: &str| -> io::Result<(Vec<u8>, Vec<u8>)> {
        let output = Command::new(&executable)
            .args(["render", "-e", "text", "--color", "always", "-t", theme])
            .arg(&source)
            .env("TERM", "xterm-256color")
            .env("COLORTERM", "truecolor")
            .env_remove("NO_COLOR")
            .env_remove("COLORFGBG")
            .output()?;
        if !output.status.success() {
            return Err(io::Error::other(format!(
                "render -t {theme} exited {}: {}",
                output.status,
                String::from_utf8_lossy(&output.stderr)
            )));
        }
        let pairs = stroke_colours(&output.stdout);
        let sgr = |glyph: char| {
            pairs
                .iter()
                .find(|(_, found)| *found == glyph)
                .map(|(sgr, _)| sgr.clone())
        };
        let border = sgr('┌');
        let connector = pairs
            .iter()
            .find(|(ink, glyph)| *glyph == '─' && Some(ink) != border.as_ref())
            .map(|(ink, _)| ink.clone());
        match (border, connector) {
            (Some(border), Some(connector)) => Ok((border, connector)),
            _ => Err(io::Error::other(format!(
                "render -t {theme} must colour border and connector strokes: {}",
                String::from_utf8_lossy(&output.stdout)
            ))),
        }
    };
    let (light_border, light_connector) = render_strokes("elegant-light")?;
    let (dark_border, dark_connector) = render_strokes("elegant-dark")?;
    assert_ne!(
        light_border,
        dark_border,
        "render references: elegant-light and elegant-dark border SGRs must differ: {} vs {}",
        String::from_utf8_lossy(&light_border),
        String::from_utf8_lossy(&dark_border)
    );
    assert_ne!(
        light_connector,
        dark_connector,
        "render references: elegant-light and elegant-dark connector SGRs must differ: {} vs {}",
        String::from_utf8_lossy(&light_connector),
        String::from_utf8_lossy(&dark_connector)
    );
    let assert_strokes = |label: &str, frame: &[u8], border: &[u8], connector: &[u8]| {
        let pairs = stroke_colours(frame);
        let text = String::from_utf8_lossy(frame);
        assert!(
            pairs.iter().any(|(ink, ch)| ink == border && *ch == '┌'),
            "{label} frame must stroke borders with the render SGR {}: {text}",
            String::from_utf8_lossy(border)
        );
        assert!(
            pairs.iter().any(|(ink, ch)| ink == connector && *ch == '─'),
            "{label} frame must stroke connectors with the render SGR {}: {text}",
            String::from_utf8_lossy(connector)
        );
    };
    let write_keys = |process: &mut Running, keys: &[u8]| -> io::Result<()> {
        process
            .child
            .stdin
            .as_mut()
            .ok_or_else(|| io::Error::other("missing pty input"))?
            .write_all(keys)
    };
    let mut command = Command::new("script");
    command
        .args([
            "-q",
            "-e",
            "-f",
            "-c",
            "stty cols 80 rows 24; exec \"$EMD_BIN\" view --graphics cells --color always -t elegant-light \"$FILE\"",
            "/dev/null",
        ])
        .env("EMD_BIN", &executable)
        .env("FILE", &source)
        .env("COLORTERM", "truecolor")
        .env("TERM", "xterm-256color")
        .env_remove("NO_COLOR")
        .env_remove("COLORFGBG");
    let mut process = Running::spawn(&mut command)?;
    let initial = await_frame(&process, b"startnode")?;
    assert_strokes("initial light", &initial, &light_border, &light_connector);
    write_keys(&mut process, &[b'l'; 200])?;
    let panned = await_frame(&process, b"julietend")?;
    assert!(
        !String::from_utf8_lossy(&panned).contains("startnode"),
        "panned frame must move past startnode: {}",
        String::from_utf8_lossy(&panned)
    );
    assert_strokes("panned light", &panned, &light_border, &light_connector);
    write_keys(&mut process, b"t")?;
    let themed = await_frame(&process, &dark_connector)?;
    assert_strokes("themed dark", &themed, &dark_border, &dark_connector);
    assert!(
        !stroke_colours(&themed).contains(&(light_border.clone(), '┌')),
        "themed frame must not keep the light border SGR {}: {}",
        String::from_utf8_lossy(&light_border),
        String::from_utf8_lossy(&themed)
    );
    write_keys(&mut process, b"q")?;
    process.collect()?;
    Ok(())
}

#[test]
fn view_pty_stale_pixel_frame_keeps_colour_in_cells() -> io::Result<()> {
    let scratch = Scratch::new()?;
    let source = scratch.write(
        "blocks.md",
        "```mermaid\nflowchart LR\n  A[alpha] --> B\n```\n\n```mermaid\nflowchart LR\n  A[broken --> B\n```\n",
    )?;
    let mut command = Command::new("script");
    command
        .args([
            "-q",
            "-e",
            "-f",
            "-c",
            "stty cols 144 rows 10; exec \"$EMD_BIN\" view --graphics sixel --color always -t elegant-light \"$FILE\"",
            "/dev/null",
        ])
        .env("EMD_BIN", fs::canonicalize(binary())?)
        .env("FILE", source)
        .env("COLORTERM", "truecolor")
        .env("TERM", "xterm-256color")
        .env_remove("NO_COLOR");
    let mut process = Running::spawn(&mut command)?;
    let mut input = process
        .child
        .stdin
        .take()
        .ok_or_else(|| io::Error::other("missing pty input"))?;
    await_frame(&process, b"REV 1")?;
    input.write_all(b"n")?;
    await_frame(&process, b"STALE revision 1; latest revision 2 has errors")?;
    input.write_all(b"g")?;
    let frame = await_frame(&process, b"STALE revision 1; latest revision 3 has errors")?;
    input.write_all(b"q")?;
    process.collect()?;

    let text = String::from_utf8_lossy(&frame);
    assert!(text.contains(" | cells | "), "expected cell mode: {text}");
    assert!(text.contains("alpha"), "missing last good label: {text}");
    assert!(
        stroke_colours(&frame).iter().any(|(_, ch)| *ch == '┌'),
        "missing last good border colour: {text}"
    );
    Ok(())
}

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../internal/cli/testdata/view")
}

fn replay(executable: &Path, source: &str, script: &Path) -> io::Result<String> {
    let mut process = Running::spawn(
        Command::new(executable)
            .current_dir(fixtures())
            .arg("view")
            .arg(source)
            .arg("--script")
            .arg(script)
            .args(["--color", "never", "-t", "elegant-light"]),
    )?;
    String::from_utf8(process.collect()?).map_err(io::Error::other)
}

#[test]
fn view_scripts() -> io::Result<()> {
    let executable = fs::canonicalize(binary())?;
    for name in [
        "empty",
        "unknown",
        "first-error",
        "stale",
        "oversize",
        "resize",
        "recreate",
        "keys",
    ] {
        let expected = fs::read_to_string(fixtures().join(format!("{name}.txt")))?;
        let frame = replay(
            &executable,
            &format!("{name}.mmd"),
            Path::new(&format!("{name}.script")),
        )?;
        assert_eq!(frame, expected, "frame differs from {name}.txt");
    }
    Ok(())
}

#[test]
fn view_scripts_keep_the_error_count_visible_when_wide() -> io::Result<()> {
    let scratch = Scratch::new()?;
    let script = scratch.write("empty-wide.script", "settle\nresize 160 24\n")?;
    let executable = fs::canonicalize(binary())?;
    let wide = replay(&executable, "empty.mmd", &script)?;
    assert_eq!(
        wide.lines().count(),
        24,
        "empty wide frame must keep 24 rows"
    );
    assert!(
        wide.lines().all(|line| line.chars().count() == 160),
        "empty wide frame rows must have 160 scalar values: {wide}"
    );
    assert!(
        wide.contains("E 1 errors W 0 warnings"),
        "the empty revision keeps its common/empty-source error when the counters fit: {wide}"
    );
    Ok(())
}

#[test]
fn view_script_reload() -> io::Result<()> {
    let scratch = Scratch::new()?;
    let script = scratch.write("reload.script", "settle\nfile-delete\nkey r\nsettle\n")?;
    let executable = fs::canonicalize(binary())?;
    let frame = replay(&executable, "stale.mmd", &script)?;
    assert!(
        !frame.contains("WATCH LOST") && frame.contains("REV 2"),
        "key r must read the file again and clear the lost watch: {frame}"
    );
    Ok(())
}

#[test]
fn render_file_output_under_pty_matches_pipe_when_auto_colour() -> io::Result<()> {
    let scratch = Scratch::new()?;
    let source = scratch.write("demo.mmd", "flowchart LR\n  A[Alpha] --> B[Beta]\n")?;
    let pty_out = scratch.0.join("pty.txt");
    let pipe_out = scratch.0.join("pipe.txt");
    let executable = fs::canonicalize(binary())?;

    let status = Command::new("script")
        .args([
            "-q",
            "-e",
            "-f",
            "-c",
            "exec \"$EMD_BIN\" render -e text -o \"$OUT\" \"$FILE\"",
            "/dev/null",
        ])
        .env("EMD_BIN", &executable)
        .env("OUT", &pty_out)
        .env("FILE", &source)
        .env("TERM", "xterm-256color")
        .env("COLORTERM", "truecolor")
        .env_remove("NO_COLOR")
        .env_remove("CLICOLOR_FORCE")
        .env_remove("FORCE_COLOR")
        .status()?;
    assert!(status.success());

    let status = Command::new(&executable)
        .args(["render", "-e", "text", "-o"])
        .arg(&pipe_out)
        .arg(&source)
        .env("TERM", "xterm-256color")
        .env("COLORTERM", "truecolor")
        .env_remove("NO_COLOR")
        .env_remove("CLICOLOR_FORCE")
        .env_remove("FORCE_COLOR")
        .status()?;
    assert!(status.success());

    let pty_bytes = fs::read_to_string(&pty_out)?;
    let pipe_bytes = fs::read_to_string(&pipe_out)?;
    assert_eq!(pty_bytes, pipe_bytes);
    assert!(!pty_bytes.contains("\x1b["));
    Ok(())
}

#[test]
fn markdown_host_positions_missing_blocks_eager_nav_and_20x5_diag_scroll() -> io::Result<()> {
    let scratch = Scratch::new()?;
    let executable = fs::canonicalize(binary())?;

    let host = scratch.write(
        "guide.md",
        "# Guía de diseño — 日本語\r\n\r\n```mermaid\r\nflowchart LR\r\n  A[OK] --> B[Done]\r\n```\r\n\r\n> Nota previa:\r\n> ```mermaid\r\n> flowchart LR\r\n>   A[unclosed --> B\r\n> ```\r\n",
    )?;
    let check_out = Command::new(&executable)
        .args(["check", "--color", "never"])
        .arg(&host)
        .output()?;
    assert_eq!(check_out.status.code(), Some(1));
    let check_text = String::from_utf8_lossy(&check_out.stdout);
    assert!(check_text.contains(":11:6:"), "check output: {check_text}");

    let host_script = scratch.write("host.script", "settle\nkey n\nsettle\nkey d\n")?;
    let host_frame = replay(&executable, &host.to_string_lossy(), &host_script)?;
    assert!(host_frame.contains("11:6 "), "view frame: {host_frame}");

    let two = scratch.write(
        "two.md",
        "```mermaid\nflowchart LR\n  A[First] --> B\n```\n\n```mermaid\nflowchart LR\n  C[Second] --> D\n```\n",
    )?;
    let one = scratch.write(
        "one.md",
        "```mermaid\nflowchart LR\n  X[OnlyOne] --> Y\n```\n",
    )?;
    let nofence = scratch.write("nofence.md", "# Plain\n\nNo fences.\n")?;

    let eager_script = scratch.write("eager.script", "key n\nsettle\n")?;
    let eager_frame = replay(&executable, &two.to_string_lossy(), &eager_script)?;
    assert!(
        eager_frame.contains("Second") && eager_frame.contains("flowchart 2/2"),
        "eager nav frame: {eager_frame}"
    );

    let del_script = scratch.write(
        "del.script",
        &format!("settle\nfile-change {}\nsettle\n", nofence.display()),
    )?;
    let del_frame = replay(&executable, &one.to_string_lossy(), &del_script)?;
    assert!(
        del_frame.contains("no Mermaid blocks found in")
            && !del_frame.contains("OnlyOne")
            && del_frame.contains("E 0 errors W 0 warnings"),
        "deleted fence frame: {del_frame}"
    );

    let restore_script = scratch.write(
        "restore.script",
        &format!(
            "settle\nfile-change {}\nsettle\nfile-change {}\nsettle\n",
            nofence.display(),
            one.display()
        ),
    )?;
    let restored_frame = replay(&executable, &one.to_string_lossy(), &restore_script)?;
    assert!(
        restored_frame.contains("OnlyOne") && restored_frame.contains("flowchart 1/1"),
        "restored frame: {restored_frame}"
    );

    // C10: 20x5 diagnostics navigation reaches second error tail and leaves diagram pan intact.
    let wide = scratch.write(
        "wide.mmd",
        "flowchart LR\n  A[StartAlpha] --> B[Bravo] --> C[Charlie] --> D[Delta] --> E[Echo] --> F[FoxtrotEnd]\n",
    )?;
    let two_err = scratch.write(
        "two-errors.mmd",
        "flowchart LR\n  A[unclosed_first_label --> B\n  C[unclosed_second_label --> D\n",
    )?;
    let tail_script = scratch.write(
        "tail.script",
        &format!(
            "settle\nkey l\nkey l\nkey l\nkey l\nkey l\nfile-change {}\nsettle\nresize 20 5\nkey d\nkey j\nkey l\nkey l\nkey l\nkey l\nkey l\nkey l\nkey l\nkey l\nkey l\nkey l\nkey l\n",
            two_err.display()
        ),
    )?;
    let tail_frame = replay(&executable, &wide.to_string_lossy(), &tail_script)?;
    assert_eq!(tail_frame.lines().count(), 5);
    assert!(
        tail_frame.contains("do not match"),
        "expected tail of second error at 20x5: {tail_frame}"
    );

    let base_script = scratch.write(
        "base.script",
        &format!(
            "settle\nkey l\nkey l\nkey l\nkey l\nkey l\nfile-change {}\nsettle\nresize 20 5\nresize 80 24\n",
            two_err.display()
        ),
    )?;
    let nav_script = scratch.write(
        "nav20.script",
        &format!(
            "settle\nkey l\nkey l\nkey l\nkey l\nkey l\nfile-change {}\nsettle\nresize 20 5\nkey d\nkey j\nkey l\nkey l\nkey 0\nresize 80 24\nkey esc\n",
            two_err.display()
        ),
    )?;
    assert_eq!(
        replay(&executable, &wide.to_string_lossy(), &nav_script)?,
        replay(&executable, &wide.to_string_lossy(), &base_script)?
    );
    Ok(())
}
