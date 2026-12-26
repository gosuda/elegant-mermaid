//! `emd.json` discovery per input directory, with the flag overrides applied.

use super::flags::{Flags, code_list};
use crate::error::CliError;
use crate::input;
use elegant_mermaid::{LintConfig, lint};
use std::collections::BTreeMap;
use std::path::{Component, Path, PathBuf};

pub struct Resolver<'a> {
    flags: &'a Flags,
    by_dir: BTreeMap<PathBuf, LintConfig>,
}

impl<'a> Resolver<'a> {
    pub fn new(flags: &'a Flags) -> Self {
        Resolver {
            flags,
            by_dir: BTreeMap::new(),
        }
    }

    /// The configuration for one input: the file found from the input's
    /// directory (or named, or skipped), then `--select` and `--ignore`
    /// replacing the file's lists when given.
    pub fn for_input(&mut self, input: &Path) -> Result<LintConfig, CliError> {
        let parent = input.parent().unwrap_or_else(|| Path::new(""));
        let dir = if parent.as_os_str().is_empty() {
            PathBuf::from(".")
        } else {
            parent.to_path_buf()
        };
        let key = if self.flags.config_file.is_empty() && !self.flags.no_config {
            dir.clone()
        } else {
            PathBuf::new()
        };
        if !self.by_dir.contains_key(&key) {
            let loaded = self.resolve(&dir)?;
            self.by_dir.insert(key.clone(), loaded);
        }
        let mut config = self.by_dir.get(&key).cloned().unwrap_or_default();
        let select = code_list(&self.flags.select);
        if !select.is_empty() {
            config.select = select;
        }
        let ignore = code_list(&self.flags.ignore);
        if !ignore.is_empty() {
            config.ignore = ignore;
        }
        Ok(config)
    }

    fn resolve(&self, dir: &Path) -> Result<LintConfig, CliError> {
        if !self.flags.config_file.is_empty() {
            return load(&self.flags.config_file);
        }
        if self.flags.no_config {
            return Ok(LintConfig::default());
        }
        find(dir)
    }
}

fn load(path: &str) -> Result<LintConfig, CliError> {
    let bytes = std::fs::read(path).map_err(|e| input::read_error(path, e))?;
    Ok(lint::parse_config(path, &String::from_utf8_lossy(&bytes))?)
}

fn clean_absolute(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for component in path.components() {
        match component {
            Component::Prefix(_) | Component::RootDir | Component::Normal(_) => {
                out.push(component.as_os_str());
            }
            Component::CurDir => {}
            Component::ParentDir => {
                if out.file_name().is_some() {
                    out.pop();
                }
            }
        }
    }
    out
}

/// Walks up from `dir` to the first `emd.json`, or to the filesystem root.
fn find(dir: &Path) -> Result<LintConfig, CliError> {
    let mut at = clean_absolute(&std::path::absolute(dir)?);
    loop {
        let path = at.join("emd.json");
        let label = path.to_string_lossy();
        match std::fs::read(&path) {
            Ok(bytes) => {
                return Ok(lint::parse_config(
                    label.as_ref(),
                    &String::from_utf8_lossy(&bytes),
                )?);
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(input::read_error(label.as_ref(), e).into()),
        }
        if !at.pop() {
            return Ok(LintConfig::default());
        }
    }
}

#[cfg(all(test, windows))]
mod tests {
    use super::*;

    #[test]
    fn relative_native_directory_scan_loads_nested_config() -> Result<(), Box<dyn std::error::Error>>
    {
        let root = std::env::temp_dir().join(format!("emd-config-native-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let nested = root.join("docs").join("nested");
        std::fs::create_dir_all(&nested)?;
        std::fs::write(
            nested.join("emd.json"),
            "{\"lint\":{\"ignore\":[\"flowchart/duplicate-ids\"]}}",
        )?;
        let input = nested.join("diagram.mmd").to_string_lossy().into_owned();
        let flags = Flags::default();
        let mut resolver = Resolver::new(&flags);
        let config = resolver.for_input(Path::new(&input))?;
        assert_eq!(config.ignore, vec!["flowchart/duplicate-ids"]);

        std::fs::remove_dir_all(&root)?;
        Ok(())
    }
}
