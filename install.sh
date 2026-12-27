#!/usr/bin/env bash
set -euo pipefail

repository="gosuda/elegant-mermaid"
work_dir=""
staged_bin=""

die() {
  printf 'emd install: %s\n' "$*" >&2
  exit 1
}

cleanup_install_state() {
  [ -z "$staged_bin" ] || rm -f -- "$staged_bin"
  [ -z "$work_dir" ] || rm -rf -- "$work_dir"
}

require_secure_base_url() {
  local base="$1" scheme authority
  local host_pattern='^([A-Za-z0-9.-]+|\[[0-9A-Fa-f:.]+\])(:[0-9]+)?$'
  [[ "$base" == *://* ]] || die "EMD_BASE_URL must start with https://"
  [[ "$base" != *[\?#]* ]] || die "EMD_BASE_URL must not contain a query or fragment"
  scheme="$(printf '%s' "${base%%://*}" | tr '[:upper:]' '[:lower:]')"
  authority="${base#*://}"
  authority="${authority%%/*}"
  case "$authority" in
    *@*) die "EMD_BASE_URL must not contain credentials" ;;
  esac
  [[ "$authority" =~ $host_pattern ]] || die "EMD_BASE_URL must name a plain host with an optional port"
  case "$scheme" in
    https) ;;
    http)
      case "$authority" in
        localhost | localhost:* | 127.0.0.1 | 127.0.0.1:* | "[::1]" | "[::1]":*) ;;
        *) die "EMD_BASE_URL must use https unless the host is loopback" ;;
      esac
      ;;
    *) die "EMD_BASE_URL must start with https://" ;;
  esac
}

detect_linux_libc() {
  if [ -n "${EMD_LIBC:-}" ]; then
    case "$EMD_LIBC" in
      gnu | musl)
        printf '%s\n' "$EMD_LIBC"
        return 0
        ;;
      *)
        die "unsupported EMD_LIBC '$EMD_LIBC'; expected gnu or musl"
        ;;
    esac
  fi
  printf 'musl\n'
}

resolve_explicit_target() {
  local tag="$1" target="$2"
  case "$target" in
    x86_64-unknown-linux-gnu | x86_64-unknown-linux-musl | \
    aarch64-unknown-linux-gnu | aarch64-unknown-linux-musl | \
    aarch64-apple-darwin | x86_64-apple-darwin | universal-apple-darwin)
      printf 'emd-%s-%s|emd\n' "$tag" "$target"
      ;;
    freebsd-amd64 | freebsd-arm64)
      printf 'emd-go-%s-%s|emd-go\n' "$tag" "$target"
      ;;
    *)
      die "unsupported EMD_TARGET '$target'"
      ;;
  esac
}

resolve_archive_spec() {
  local tag="$1" os_name arch libc
  if [ -n "${EMD_TARGET:-}" ]; then
    resolve_explicit_target "$tag" "$EMD_TARGET"
    return 0
  fi
  os_name="$(uname -s)"
  case "$(uname -m)" in
    x86_64 | amd64) arch="x86_64" ;;
    aarch64 | arm64) arch="aarch64" ;;
    *) die "unsupported architecture $(uname -m)" ;;
  esac
  case "$os_name" in
    Linux)
      libc="$(detect_linux_libc)"
      printf 'emd-%s-%s-unknown-linux-%s|emd\n' "$tag" "$arch" "$libc"
      ;;
    Darwin)
      printf 'emd-%s-%s-apple-darwin|emd\n' "$tag" "$arch"
      ;;
    FreeBSD)
      if [ "$arch" = "x86_64" ]; then
        printf 'emd-go-%s-freebsd-amd64|emd-go\n' "$tag"
        return 0
      fi
      printf 'emd-go-%s-freebsd-arm64|emd-go\n' "$tag"
      ;;
    *)
      die "unsupported OS $os_name; on Windows run install.ps1"
      ;;
  esac
}

resolve_release_tag() {
  local base="$1" tag location
  local -a redir_args=()
  if [[ "$base" == https://* ]]; then
    redir_args=(--proto-redir '=https')
  fi
  if [ -n "${EMD_VERSION:-}" ]; then
    tag="v${EMD_VERSION#v}"
  else
    location="$(curl --fail --silent --show-error --retry 3 "${redir_args[@]}" \
      --output /dev/null --write-out '%{redirect_url}' "$base/releases/latest")" \
      || die "cannot reach $base"
    tag="${location##*/}"
  fi
  [[ "$tag" =~ ^v[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?$ ]] \
    || die "cannot resolve a release version from '$tag'"
  printf '%s\n' "$tag"
}

fetch_url_status() {
  local base="$1" url="$2" dest="$3" status
  local -a redir_args=()
  if [[ "$base" == https://* ]]; then
    redir_args=(--proto-redir '=https')
  fi
  status="$(curl --silent --show-error --location --retry 3 "${redir_args[@]}" \
    --output "$dest" --write-out '%{http_code}' "$url")" || return 1
  printf '%s\n' "$status"
}

download_required_asset() {
  local base="$1" url="$2" dest="$3" status
  status="$(fetch_url_status "$base" "$url" "$dest")" || die "download failed: $url"
  [ "$status" = "200" ] || die "download failed ($status): $url"
}

sha256_hex() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -- "$1" | awk '{print tolower($1)}'
    return 0
  fi
  if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 -- "$1" | awk '{print tolower($1)}'
    return 0
  fi
  if command -v sha256 >/dev/null 2>&1; then
    sha256 -q -- "$1" | tr '[:upper:]' '[:lower:]'
    return 0
  fi
  die "no SHA-256 tool found (expected sha256sum, shasum, or sha256)"
}

extract_expected_digest() {
  local sum_file="$1" archive_name="$2" mode="$3"
  local line="" matched="" expected="" named="" extra=""
  while IFS= read -r line || [ -n "$line" ]; do
    line="${line%$'\r'}"
    [[ "$line" =~ [^[:space:]] ]] || continue
    IFS=$' \t' read -r expected named extra <<<"$line" || true
    [[ "$expected" =~ ^[0-9A-Fa-f]{64}$ ]] || die "invalid checksum format in ${sum_file##*/}"
    [ -n "$named" ] || die "invalid checksum format in ${sum_file##*/}"
    [ -z "$extra" ] || die "invalid checksum format in ${sum_file##*/}"
    named="${named#\*}"
    if [ "$mode" = "single" ] && [ "$named" != "$archive_name" ]; then
      die "checksum file ${sum_file##*/} names '$named', expected '$archive_name'"
    fi
    if [ "$named" = "$archive_name" ]; then
      [ -z "$matched" ] || die "duplicate checksum entry for $archive_name in ${sum_file##*/}"
      matched="$(printf '%s' "$expected" | tr '[:upper:]' '[:lower:]')"
    fi
  done <"$sum_file"
  [ -n "$matched" ] || die "missing checksum entry for $archive_name in ${sum_file##*/}"
  printf '%s\n' "$matched"
}

verify_archive_checksum() {
  local base="$1" tag="$2" archive_path="$3" archive_name sum_url status expected actual
  archive_name="${archive_path##*/}"
  sum_url="$base/releases/download/$tag/$archive_name.sha256"
  status="$(fetch_url_status "$base" "$sum_url" "$archive_path.sha256")" \
    || die "download failed: $sum_url"
  if [ "$status" = "200" ]; then
    expected="$(extract_expected_digest "$archive_path.sha256" "$archive_name" "single")"
  elif [ "$status" = "404" ]; then
    rm -f -- "$archive_path.sha256"
    download_required_asset "$base" "$base/releases/download/$tag/SHA256SUMS" "$work_dir/SHA256SUMS"
    expected="$(extract_expected_digest "$work_dir/SHA256SUMS" "$archive_name" "manifest")"
  else
    die "download failed ($status): $sum_url"
  fi
  actual="$(sha256_hex "$archive_path")"
  [ "$expected" = "$actual" ] \
    || die "checksum mismatch for $archive_name: expected '$expected', got '$actual'"
}

stage_installed_binary() {
  local source_bin="$1" dest_dir="$2" version="$3" report want
  want="emd $version"
  [ ! -d "$dest_dir/emd" ] || die "destination $dest_dir/emd is a directory"
  staged_bin="$dest_dir/.emd.$$"
  install -m 0755 -- "$source_bin" "$staged_bin"
  report="$("$staged_bin" --version 2>/dev/null)" || die "the downloaded binary does not run on this system"
  [ "$report" = "$want" ] || die "the downloaded binary reports '$report', want '$want'"
  mv -f -- "$staged_bin" "$dest_dir/emd"
  staged_bin=""
  report="$("$dest_dir/emd" --version 2>/dev/null)" || die "the installed binary does not run"
  [ "$report" = "$want" ] || die "the installed binary reports '$report', want '$want'"
}

main() {
  local raw_base="${EMD_BASE_URL:-https://github.com/$repository}"
  local install_dir="${EMD_INSTALL_DIR:-$HOME/.local/bin}"
  local base tag spec pkg_name member_bin archive
  require_secure_base_url "$raw_base"
  base="${raw_base%/}"

  tag="$(resolve_release_tag "$base")"
  spec="$(resolve_archive_spec "$tag")"
  pkg_name="${spec%%|*}"
  member_bin="${spec##*|}"
  archive="${pkg_name}.tar.gz"

  work_dir="$(mktemp -d)"
  trap cleanup_install_state EXIT
  trap 'exit 130' INT
  trap 'exit 143' TERM

  printf 'Downloading %s (%s)\n' "$archive" "$tag"
  download_required_asset "$base" "$base/releases/download/$tag/$archive" "$work_dir/$archive"
  verify_archive_checksum "$base" "$tag" "$work_dir/$archive"
  tar -xzf "$work_dir/$archive" -C "$work_dir" "$pkg_name/$member_bin"
  mkdir -p -- "$install_dir"
  install_dir="$(cd -- "$install_dir" && pwd)" || die "cannot use the install directory $install_dir"
  stage_installed_binary "$work_dir/$pkg_name/$member_bin" "$install_dir" "${tag#v}"

  printf 'Installed emd to %s/emd\n' "$install_dir"
  case ":$PATH:" in
    *":$install_dir:"*) ;;
    *) printf 'Add it to your PATH: export PATH="%s:$PATH"\n' "$install_dir" ;;
  esac
}

main "$@"
