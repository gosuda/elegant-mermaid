use crate::error::{CliError, UsageError};
use crate::options;
use elegant_mermaid::lint::{self, ConfigError};

pub fn run(args: &[String]) -> (String, String, i32) {
    match explain(args) {
        Ok(stdout) => (stdout, String::new(), 0),
        Err(error) => (String::new(), format!("{error}\n"), 2),
    }
}

fn explain(args: &[String]) -> Result<String, CliError> {
    let (format, operands) = parse(args)?;
    options::choice(&format, "--output-format", &["text", "json"])?;
    let code = match operands.as_slice() {
        [] => return Err(UsageError::MissingCode.into()),
        [code] => code,
        [_, extra, ..] => {
            return Err(UsageError::ExtraCode {
                extra: extra.clone(),
            }
            .into());
        }
    };
    let row =
        lint::describe(code).ok_or_else(|| ConfigError::UnknownCode { code: code.clone() })?;
    Ok(if format == "json" {
        lint::explain_json(&row)
    } else {
        lint::explain_text(&row)
    })
}

fn parse(args: &[String]) -> Result<(String, Vec<String>), UsageError> {
    let mut format = String::from("text");
    let mut operands = Vec::new();
    let mut rest = args.iter();
    while let Some(arg) = rest.next() {
        if arg == "--" {
            operands.extend(rest.cloned());
            break;
        }
        if !options::is_flag(arg) {
            operands.push(arg.clone());
            continue;
        }
        let flag = options::split_flag(arg).filter(|flag| flag.name == "output-format");
        let Some(flag) = flag else {
            return Err(UsageError::UnknownFlag {
                flag: arg.clone(),
                command: "explain",
            });
        };
        format = flag.value(arg, || rest.next().cloned())?;
    }
    Ok((format, operands))
}
