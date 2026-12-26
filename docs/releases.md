# GitHub Releases (`v0.2.0`)

Prebuilt binaries for `emd` (native Rust CLI), `emd-go` (static pure-Go CLI, `CGO_ENABLED=0`), and `elegant-mermaid-web` (browser ES modules + WebAssembly) are published on [GitHub Releases](https://github.com/gosuda/elegant-mermaid/releases/tag/v0.2.0) alongside `SHA256SUMS`.

## One-Line Installer

Install the latest release on Linux, macOS, or FreeBSD:

```sh
curl -fsSL https://raw.githubusercontent.com/gosuda/elegant-mermaid/main/install.sh | bash
```

Or on Windows, in PowerShell:

```powershell
irm https://raw.githubusercontent.com/gosuda/elegant-mermaid/main/install.ps1 | iex
```

Both scripts resolve the latest GitHub Release tag (or `EMD_VERSION`, such as `EMD_VERSION=v0.2.0`), verify the archive against its `.sha256` checksum or `SHA256SUMS` before extracting, smoke-test `emd --version` on a staged temporary executable, and atomically install `emd` (`emd.exe` on Windows) into `~/.local/bin` (`EMD_INSTALL_DIR` overrides the destination; `EMD_NO_MODIFY_PATH=1` skips updating the user `PATH` on Windows). On Linux, `install.sh` defaults to the static `musl` build so the binary runs across glibc and musl distributions alike; set `EMD_LIBC=gnu` to request the glibc build or `EMD_TARGET=universal-apple-darwin` on macOS for the Universal2 binary.

## Manual Download & SHA-256 Verification

### Linux (`x86_64` or `aarch64`, glibc or static `musl`)

```sh
(
  set -eu
  ARCHIVE="emd-v0.2.0-x86_64-unknown-linux-musl.tar.gz"
  curl -fsSLO "https://github.com/gosuda/elegant-mermaid/releases/download/v0.2.0/${ARCHIVE}"
  curl -fsSLO "https://github.com/gosuda/elegant-mermaid/releases/download/v0.2.0/SHA256SUMS"
  LINE="$(grep -E "^[0-9a-f]{64}  ${ARCHIVE}\$" SHA256SUMS)"
  printf '%s\n' "${LINE}" | sha256sum --check --strict
  tar -xzf "${ARCHIVE}"
  mkdir -p "${HOME}/.local/bin"
  install -m 755 "emd-v0.2.0-x86_64-unknown-linux-musl/emd" "${HOME}/.local/bin/emd"
  "${HOME}/.local/bin/emd" --version
)
```

Add `${HOME}/.local/bin` to `PATH` if it is not already included (`export PATH="${HOME}/.local/bin:${PATH}"`). Replace `x86_64-unknown-linux-musl` with `x86_64-unknown-linux-gnu`, `aarch64-unknown-linux-musl`, or `aarch64-unknown-linux-gnu` as needed.

### macOS (`aarch64`, `x86_64`, or `universal-apple-darwin`)

```sh
(
  set -eu
  ARCHIVE="emd-v0.2.0-universal-apple-darwin.tar.gz"
  curl -fsSLO "https://github.com/gosuda/elegant-mermaid/releases/download/v0.2.0/${ARCHIVE}"
  curl -fsSLO "https://github.com/gosuda/elegant-mermaid/releases/download/v0.2.0/SHA256SUMS"
  LINE="$(grep -E "^[0-9a-f]{64}  ${ARCHIVE}\$" SHA256SUMS)"
  printf '%s\n' "${LINE}" | shasum -a 256 --check
  tar -xzf "${ARCHIVE}"
  mkdir -p "${HOME}/.local/bin"
  install -m 755 "emd-v0.2.0-universal-apple-darwin/emd" "${HOME}/.local/bin/emd"
  "${HOME}/.local/bin/emd" --version
)
```

Add `${HOME}/.local/bin` to `PATH` if it is not already included (`export PATH="${HOME}/.local/bin:${PATH}"`). Single-slice archives (`emd-v0.2.0-aarch64-apple-darwin.tar.gz` for Apple Silicon and `emd-v0.2.0-x86_64-apple-darwin.tar.gz` for Intel) are also published.

### Windows (`x86_64` or `aarch64` MSVC, PowerShell)

```powershell
& {
  $ErrorActionPreference = "Stop"
  $Archive = "emd-v0.2.0-x86_64-pc-windows-msvc.zip"
  Invoke-WebRequest -Uri "https://github.com/gosuda/elegant-mermaid/releases/download/v0.2.0/$Archive" -OutFile $Archive
  Invoke-WebRequest -Uri "https://github.com/gosuda/elegant-mermaid/releases/download/v0.2.0/SHA256SUMS" -OutFile SHA256SUMS
  $Match = Select-String -Path SHA256SUMS -Pattern "^([0-9a-f]{64})  $([regex]::Escape($Archive))$"
  if (-not $Match) { throw "Missing SHA256SUMS entry for $Archive" }
  $Expected = $Match.Matches[0].Groups[1].Value
  $Actual = (Get-FileHash -Algorithm SHA256 $Archive).Hash.ToLowerInvariant()
  if ($Actual -ne $Expected) { throw "SHA-256 mismatch for $Archive" }
  Expand-Archive -Path $Archive -DestinationPath . -Force
  .\emd-v0.2.0-x86_64-pc-windows-msvc\emd.exe --version
}
```

For Windows on ARM, replace `x86_64-pc-windows-msvc` with `aarch64-pc-windows-msvc`.

### Go Library (`v0.2.0`)

```sh
go get github.com/gosuda/elegant-mermaid@v0.2.0
```

### Browser ESM & WebAssembly Bundle

```sh
(
  set -eu
  ARCHIVE="elegant-mermaid-web-v0.2.0.tar.gz"
  curl -fsSLO "https://github.com/gosuda/elegant-mermaid/releases/download/v0.2.0/${ARCHIVE}"
  curl -fsSLO "https://github.com/gosuda/elegant-mermaid/releases/download/v0.2.0/SHA256SUMS"
  LINE="$(grep -E "^[0-9a-f]{64}  ${ARCHIVE}\$" SHA256SUMS)"
  printf '%s\n' "${LINE}" | sha256sum --check --strict
  tar -xzf "${ARCHIVE}"
)
```

Serve the extracted `elegant-mermaid-web-v0.2.0/` directory (`auto.js`, `index.js`, `worker.js`, `wasm/elegant_mermaid_wasm_bg.wasm`, `fonts/`, and license notices) with `.wasm` served as `application/wasm`. See [`web/README.md`](../web/README.md) for script-tag attributes and ES module options.

## Release Asset Matrix

### Native Rust CLI (`emd`, 9 Archives)

| OS | Architecture | Target Triple | Archive |
| --- | --- | --- | --- |
| Linux | x86_64 | `x86_64-unknown-linux-gnu` | `emd-v0.2.0-x86_64-unknown-linux-gnu.tar.gz` |
| Linux | x86_64 (static) | `x86_64-unknown-linux-musl` | `emd-v0.2.0-x86_64-unknown-linux-musl.tar.gz` |
| Linux | ARM64 | `aarch64-unknown-linux-gnu` | `emd-v0.2.0-aarch64-unknown-linux-gnu.tar.gz` |
| Linux | ARM64 (static) | `aarch64-unknown-linux-musl` | `emd-v0.2.0-aarch64-unknown-linux-musl.tar.gz` |
| macOS | Apple Silicon | `aarch64-apple-darwin` | `emd-v0.2.0-aarch64-apple-darwin.tar.gz` |
| macOS | Intel | `x86_64-apple-darwin` | `emd-v0.2.0-x86_64-apple-darwin.tar.gz` |
| macOS | Universal2 | `universal-apple-darwin` | `emd-v0.2.0-universal-apple-darwin.tar.gz` |
| Windows | x86_64 | `x86_64-pc-windows-msvc` | `emd-v0.2.0-x86_64-pc-windows-msvc.zip` |
| Windows | ARM64 | `aarch64-pc-windows-msvc` | `emd-v0.2.0-aarch64-pc-windows-msvc.zip` |

### Pure-Go CLI (`emd-go`, `CGO_ENABLED=0`, 11 Archives)

| OS | Architectures | Archives |
| --- | --- | --- |
| Linux | `amd64`, `arm64`, `386`, `riscv64` | `emd-go-v0.2.0-linux-{amd64,arm64,386,riscv64}.tar.gz` |
| macOS | `arm64`, `amd64` | `emd-go-v0.2.0-darwin-{arm64,amd64}.tar.gz` |
| Windows | `amd64`, `arm64`, `386` | `emd-go-v0.2.0-windows-{amd64,arm64,386}.zip` |
| FreeBSD | `amd64`, `arm64` | `emd-go-v0.2.0-freebsd-{amd64,arm64}.tar.gz` |

### Web Bundle, Checksums & SBOMs

| Asset | Contents |
| --- | --- |
| `elegant-mermaid-web-v0.2.0.tar.gz` | Self-hosted `auto.js`, `index.js`, `worker.js`, `wasm/`, `fonts/`, and license notices |
| `SHA256SUMS` | Aggregate SHA-256 checksums for all 21 archives |
| `<archive>.sha256` & `<archive>.cdx.json` | Per-archive SHA-256 checksum and CycloneDX 1.5 SBOM generated by `.depot/workflows/release.yml` |

## Release Pipeline Guarantees

`.depot/workflows/release.yml` builds and natively smoke-tests Linux `x86_64`, Linux `aarch64`, and macOS (`arm64`, `x86_64`, Universal2), cross-compiles Windows MSVC (`x86_64-pc-windows-msvc` and `aarch64-pc-windows-msvc` via `cargo-xwin`) alongside 11 pure-Go targets and the WebAssembly bundle, runs `just release-smoke`, validates `install.ps1` with the PowerShell parser and smoke-tests `install.sh` end-to-end against staged release assets, generates `SHA256SUMS`, per-archive `.sha256` files, and CycloneDX 1.5 `.cdx.json` SBOMs derived from pinned dependency manifests (`Cargo.lock`, `go.mod`, and `spec/data/SOURCES.json`), verifies tag-to-commit SHA integrity before modifying any existing release, uploads all assets to a draft release, and publishes atomically once every asset is verified.
