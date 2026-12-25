use crate::error::InputError;
use std::io::{IsTerminal, Read};
use std::path::Path;

pub const STDIN_LABEL: &str = "<stdin>";

pub fn read(path: &str) -> Result<Vec<u8>, InputError> {
    read_path(Path::new(path))
}

pub(crate) fn is_stdin(path: &Path) -> bool {
    path.as_os_str() == "-"
}

pub fn read_path(path: &Path) -> Result<Vec<u8>, InputError> {
    if !is_stdin(path) {
        return std::fs::read(path).map_err(|error| read_error(&path.to_string_lossy(), error));
    }
    if std::io::stdin().is_terminal() {
        return Err(InputError::Missing);
    }
    let mut bytes = Vec::new();
    std::io::stdin()
        .read_to_end(&mut bytes)
        .map_err(|error| read_error(STDIN_LABEL, error))?;
    Ok(bytes)
}

pub fn read_error(path: &str, source: std::io::Error) -> InputError {
    InputError::Read {
        path: path.to_owned(),
        source,
    }
}

pub fn label(path: &str) -> &str {
    if path == "-" { STDIN_LABEL } else { path }
}
