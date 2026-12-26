set shell := ["bash", "-euo", "pipefail", "-c"]

# Generate shared tables and examples; Go writes path SVGs until PR #28 aligns Rust paths, while text and font SVGs require parity
gen: build
    go run ./tools/specgen

# Check generated files, including text and font-mode SVG parity for every example
gen-check: build
    go run ./tools/specgen -check

# Refresh official Mermaid references and timings; needs network, npx, Chrome, and hyperfine, so gen-check never runs it
versus: build
    go run ./tools/versus

# Go checks: gofmt, go vet, golangci-lint, race tests, govulncheck; accepts `just go-check PKG='./x/...'`
go-check PKG='./...':
    @bin="{{ justfile_directory() }}/bin/emd-go"; just build-go || bin=''; just _go-gates {{ quote(PKG) }} "$bin"

[private]
_go-gates PKG='./...' bin=(justfile_directory() / 'bin/emd-go'):
    @status=0; \
    {{ if trim_start_match(PKG, 'PKG=') != './...' { "go test -list '.*' " + trim_start_match(PKG, 'PKG=') + " | grep '^Test' >/dev/null" } else { "true" } }} || status=1; \
    dirs="$(go list -f '{{{{.Dir}}' ./...)" || status=1; \
    packages=(); \
    while IFS= read -r dir; do packages+=("$dir"); done <<< "$dirs"; \
    changes="$(gofmt -d "${packages[@]}")" || status=1; \
    if test -n "$changes"; then printf '%s\n' "$changes"; status=1; fi; \
    go vet {{ trim_start_match(PKG, 'PKG=') }} || status=1; \
    go tool golangci-lint run || status=1; \
    if test -x {{ quote(bin) }}; then EMD_BIN={{ quote(bin) }} go test -race {{ trim_start_match(PKG, 'PKG=') }} || status=1; else status=1; fi; \
    go tool govulncheck ./... || status=1; \
    exit "$status"

# Rust checks: fmt, clippy, nextest, cargo-deny, doc tests; accepts `just rust-check FILTER=name`
rust-check FILTER='':
    @bin="{{ justfile_directory() }}/bin/emd-rs"; just build-rs || bin=''; just _rust-gates {{ quote(FILTER) }} "$bin"

[private]
_rust-gates FILTER='' bin=(justfile_directory() / 'bin/emd-rs'):
    @status=0; \
    cargo fmt --check || status=1; \
    cargo clippy --all-targets --all-features --locked -- -D warnings || status=1; \
    if test -x {{ quote(bin) }}; then EMD_BIN={{ quote(bin) }} cargo nextest run --all-features --locked --no-fail-fast {{ trim_start_match(FILTER, 'FILTER=') }} {{ if trim_start_match(FILTER, 'FILTER=') == '' { '--no-tests=pass' } else { '--no-tests=fail' } }} || status=1; else status=1; fi; \
    cargo deny --locked check || status=1; \
    cargo test --doc --locked --no-fail-fast -p elegant-mermaid || status=1; \
    exit "$status"

# Pinned house linter revision; the verify workflow reads it with `just --evaluate sloplint_rev`
sloplint_rev := "902c7ca09ead95ef9cb13dc25b2b6eff2fa55d18"
# The install root names the revision, so a new pin never reuses an old binary
sloplint_root := justfile_directory() / ".tools" / ("sloplint-" + sloplint_rev)

# House lint: upstream standard profile, failing on major findings
slop: _sloplint-install
    "{{ sloplint_root }}/bin/sloplint" check . --format agent --strictness standard --mode threshold --fail-on major

[private]
_sloplint-install:
    #!/usr/bin/env bash
    set -euo pipefail
    root="{{ sloplint_root }}"
    if test -x "$root/bin/sloplint"; then exit 0; fi
    cargo install --git https://github.com/gosuda/sloplint --rev {{ sloplint_rev }} --locked --root "$root" sloplint

# Build the Go CLI only: bin/emd-go
build-go:
    GOENV=off GOCACHEPROG='' go build -trimpath -o bin/emd-go ./cmd/emd

# Build the Rust CLI only: bin/emd-rs
build-rs:
    mkdir -p bin
    cargo build --release --locked -p emd-cli
    cp "${CARGO_TARGET_DIR:-target}/release/emd" bin/emd-rs

# Build both binaries: bin/emd-go and bin/emd-rs
build: build-go build-rs

# Build both WebAssembly engines into playground/static: Go into wasm/, and Rust once, as the browser package in web/
playground-wasm: web-package
    rm -rf playground/static/wasm playground/static/web
    mkdir -p playground/static/wasm
    GOENV=off GOCACHEPROG='' GOOS=js GOARCH=wasm go build -trimpath -o playground/static/wasm/emd-go.wasm ./cmd/emd-wasm
    cp "$(GOENV=off GOCACHEPROG='' go env GOROOT)/lib/wasm/wasm_exec.js" playground/static/wasm/wasm_exec.js
    cp -R web/dist playground/static/web

# Render the default playground source as the sample output that the page shows before the engines load
playground-sample:
    node --input-type=module -e "process.stdout.write((await import('./playground/src/lib/defaults.ts')).DEFAULT_SOURCE)" | GOENV=off GOCACHEPROG='' go run ./cmd/emd render -e text --charset unicode --color never -t elegant-light > playground/src/lib/initial-text.txt

# Go wasm, Rust wasm, and both native binaries give the same bytes on every tenth corpus file
wasm-parity: build playground-wasm
    node --test playground/scripts/wasm-parity.test.mjs
    node playground/scripts/wasm-parity.mjs

# Playground checks: Biome, svelte-check, and the Vitest unit tests
playground-check:
    pnpm --dir playground install --frozen-lockfile
    pnpm --dir playground exec biome check .
    pnpm --dir playground check
    pnpm --dir playground exec vitest run

# Prerender the browser application with its worker assets and the browser package, which the live example also uses
playground-build: build playground-wasm
    node playground/scripts/initial-text.mjs
    pnpm --dir playground build

# Playground end-to-end tests in Playwright against the built site
playground-e2e: playground-build
    pnpm --dir playground install --frozen-lockfile
    pnpm --dir playground exec playwright test
    PLAYGROUND_SERVER_MODE=dev pnpm --dir playground exec playwright test --grep 'both engines render the default source'

# Verify built Pages WASM bundles exist before upload
pages-preflight:
    GOENV=off GOCACHEPROG='' go run ./tools/releasesmoke -check-pages-dir playground/build

# Smoke-test the built Pages artifact directory directly under BASE_PATH after its WASM preflight
pages-smoke: pages-preflight
    test -s playground/build/wasm/emd-go.wasm
    test -s playground/build/wasm/wasm_exec.js
    test -s playground/build/web/wasm/elegant_mermaid_wasm.js
    test -s playground/build/web/wasm/elegant_mermaid_wasm_bg.wasm
    node playground/scripts/pages-smoke.mjs

# Verify single-version agreement, pnpm pins, WASM version metadata, and staged candidate CLI commands
release-smoke VERSION='': build playground-wasm
    #!/usr/bin/env bash
    set -euo pipefail
    ver={{ quote(trim_start_match(VERSION, 'VERSION=')) }}
    if [ -n "$ver" ]; then
      GOENV=off GOCACHEPROG='' go run ./tools/releasesmoke -require-wasm -version "$ver"
    else
      GOENV=off GOCACHEPROG='' go run ./tools/releasesmoke -require-wasm
    fi

# Build the browser package into web/dist: the TypeScript modules, the Rust WebAssembly engine, the Inter fonts, and the notices
web-package:
    pnpm --dir web install --frozen-lockfile
    cargo build --locked --release --target wasm32-unknown-unknown -p elegant-mermaid-wasm
    rm -rf web/dist
    pnpm --dir web exec tsc -p tsconfig.build.json
    wasm-bindgen --target web --no-typescript --out-dir web/dist/wasm --out-name elegant_mermaid_wasm "${CARGO_TARGET_DIR:-target}/wasm32-unknown-unknown/release/elegant_mermaid_wasm.wasm"
    mkdir -p web/dist/fonts
    cp spec/data/fonts/Inter-Regular.woff2 spec/data/fonts/Inter-SemiBold.woff2 spec/data/fonts/LICENSE.txt web/dist/fonts/
    cp LICENSE NOTICE THIRD_PARTY_NOTICES.md web/dist/

# Browser package checks: Biome and the TypeScript types of the package and its tests
web-check:
    pnpm --dir web install --frozen-lockfile
    pnpm --dir web exec biome check .
    pnpm --dir web check

# Browser package tests in Playwright: the ESM API against the native CLI, and the drop-in script on fixture pages
web-e2e: build web-package
    pnpm --dir web exec playwright test

# Lean build with warnings as errors, then the proof hygiene audit
proofs: proofs-build proofs-audit

# Lean build with warnings as errors; the proof hygiene audit runs separately
proofs-build:
    cd proofs && lake build --wfail

# Proof hygiene audit; fails without removing the built geometry executable
proofs-audit:
    bash proofs/scripts/audit.sh

# TLC model check of the preview scheduler
model:
    java -cp .tools/tla2tools.jar tlc2.TLC -config models/PreviewScheduler.cfg -workers auto models/PreviewScheduler.tla

# Go, Rust, and Lean kernels agree on the generated cases
kernel-diff: build proofs
    mkdir -p corpus/.cache/kernel
    GOENV=off GOCACHEPROG='' go run ./tools/kernelgen > corpus/.cache/kernel/cases.txt
    proofs/.lake/build/bin/geomcheck eval corpus/.cache/kernel/cases.txt > corpus/.cache/kernel/lean.out
    bin/emd-go kernel-eval corpus/.cache/kernel/cases.txt > corpus/.cache/kernel/go.out
    bin/emd-rs kernel-eval corpus/.cache/kernel/cases.txt > corpus/.cache/kernel/rust.out
    cmp corpus/.cache/kernel/lean.out corpus/.cache/kernel/go.out
    cmp corpus/.cache/kernel/lean.out corpus/.cache/kernel/rust.out

geomcheck := "proofs/.lake/build/bin/geomcheck"

# Print the selected corpus paths; accepts KIND=<kind> SAMPLE=<n> JOBS=<n> FILES=<list file>
_corpus *ARGS:
    #!/usr/bin/env bash
    set -euo pipefail
    kind="" sample=1 files=""
    for arg in {{ ARGS }}; do
      case "$arg" in
        KIND=*) kind="${arg#KIND=}" ;;
        SAMPLE=*) sample="${arg#SAMPLE=}" ;;
        FILES=*) files="${arg#FILES=}" ;;
        JOBS=*) ;;
        *) echo "unknown argument $arg; expected KIND=, SAMPLE=, JOBS=, or FILES=" >&2; exit 2 ;;
      esac
    done
    if [ -n "$files" ]; then cat "$files"; else git ls-files -- 'corpus/*.mmd' ':!corpus/_out-of-scope/*' ':!corpus/termgfx/*'; fi \
      | awk -v kind="$kind" 'kind == "" || index($0, "corpus/" kind "/") == 1' \
      | LC_ALL=C sort \
      | awk -v n="$sample" '(NR - 1) % n == 0'

# Print the worker count: JOBS=<n>, else the processor count
_jobs *ARGS:
    #!/usr/bin/env bash
    set -euo pipefail
    jobs="$(nproc)"
    for arg in {{ ARGS }}; do
      case "$arg" in JOBS=*) jobs="${arg#JOBS=}" ;; esac
    done
    echo "$jobs"

# Run one private per-file recipe over the selected corpus paths in parallel
_each RECIPE *ARGS:
    #!/usr/bin/env bash
    set -uo pipefail
    list="$(mktemp)"
    trap 'rm -f -- "$list"' EXIT
    just _corpus {{ ARGS }} > "$list" || exit 2
    jobs="$(just _jobs {{ ARGS }})"
    xargs -d '\n' -P "$jobs" -n 1 just {{ RECIPE }} < "$list"
    status=$?
    echo "{{ RECIPE }}: $(wc -l < "$list") files, xargs status $status"
    test "$status" -eq 0

_oracle-one FILE:
    #!/usr/bin/env bash
    set -uo pipefail
    f={{ quote(FILE) }}
    report="$(bin/emd-go check --output-format json "$f")"
    status=$?
    case "$status" in
      0|1) ;;
      *) echo "oracle: check failed with exit $status: $f" >&2; exit 1 ;;
    esac
    printf '%s\n' "$report" | jaq -c --arg path "$f" '{path: $path, accept: (.summary.errors == 0), kind: .files[0].kind}'

# Compare accept, reject, and kind with corpus/verdicts.json and corpus/divergences.json
oracle *ARGS:
    #!/usr/bin/env bash
    set -euo pipefail
    list="$(mktemp)" ours="$(mktemp)"
    trap 'rm -f -- "$list" "$ours"' EXIT
    just _corpus {{ ARGS }} > "$list"
    jobs="$(just _jobs {{ ARGS }})"
    xargs -d '\n' -P "$jobs" -n 1 just _oracle-one < "$list" > "$ours"
    test "$(wc -l < "$ours")" -eq "$(wc -l < "$list")" || { echo "oracle: a check run printed no verdict"; exit 1; }
    report="$(jaq -rn --slurpfile ours "$ours" --slurpfile upstream corpus/verdicts.json --slurpfile rows corpus/divergences.json '
      ($upstream[0]) as $up
      | ($rows[0] | map({key: .path, value: .}) | from_entries) as $div
      | $ours[]
      | . as $o
      | {accept: $o.accept, kind: $o.kind} as $mine
      | (if $up | has($o.path) then ($up[$o.path] | {accept, kind}) else null end) as $theirs
      | if $theirs == null then "oracle: no upstream verdict: \($o.path)"
        elif $div | has($o.path) then
          (if $div[$o.path].upstream_verdict == $theirs and $div[$o.path].our_verdict == $mine then empty
           else "oracle: stale divergence row: \($o.path)" end)
        elif $theirs == $mine then empty
        else "oracle: verdict differs: \($o.path) upstream \($theirs | tojson) ours \($mine | tojson)" end')"
    echo "oracle: $(wc -l < "$list") files, $(jaq 'length' corpus/divergences.json) divergence rows"
    test -z "$report" || { echo "$report"; exit 1; }

_parity-one FILE:
    #!/usr/bin/env bash
    set -uo pipefail
    f={{ quote(FILE) }}
    meta="$f"
    if [[ "$f" =~ ^corpus/\.cache/random/([^/]+)/([0-9]{4})\.mmd$ ]]; then
      meta="$f (family=${BASH_REMATCH[1]} case=${BASH_REMATCH[2]} seed=$((10#${BASH_REMATCH[2]} + 1)))"
    fi
    same() {
      cmp -s <(bin/emd-go "$@" 2>/dev/null; echo "exit=$?") <(bin/emd-rs "$@" 2>/dev/null; echo "exit=$?") && return 0
      echo "parity: differs: comparison=\"emd $*\" $meta"
      return 1
    }
    same check --output-format json "$f" || exit 1
    same check --output-format text --color never "$f" || exit 1
    same lint --no-config --output-format json "$f" || exit 1
    bin/emd-go check --output-format json "$f" >/dev/null 2>&1; status=$?
    case "$status" in 0) ;; 1) exit 0 ;; *) echo "parity: check failed with exit $status: $meta"; exit 1 ;; esac
    works() {
      bin/emd-go "$@" >/dev/null 2>&1 || { echo "parity: go fails on an accepted file: comparison=\"emd $*\" $meta"; return 1; }
      same "$@"
    }
    works layout --profile vector "$f" || exit 1
    works layout --profile cell "$f" || exit 1
    works layout --stage model "$f" || exit 1
    works render -e svg "$f" || exit 1
    works render -e svg --svg-text paths "$f" || exit 1
    works render -e text --charset unicode --color never "$f" || exit 1
    works render -e text --charset ascii --color never "$f" || exit 1

# Go and Rust outputs equal on every selected corpus file
parity *ARGS:
    go_version="$(bin/emd-go --version)"; rs_version="$(bin/emd-rs --version)"; test "$go_version" = "$rs_version"
    just _each _parity-one {{ ARGS }}

# Compare actual Markdown assets, rewritten hosts, diagnostics, and path handling
markdown-parity: build
    GOENV=off GOCACHEPROG='' go run ./tools/markdown-parity

# Exercise platform path rules directly in the actual Markdown URL module
markdown-paths:
    #!/usr/bin/env bash
    set -euo pipefail
    dir="$(mktemp -d)"
    trap 'rm -rf "$dir"' EXIT
    rustc --edition=2024 --test crates/elegant-mermaid-cli/src/render/markdown/links.rs -o "$dir/markdown-links-tests.exe"
    "$dir/markdown-links-tests.exe"

_accept-one FILE:
    #!/usr/bin/env bash
    set -euo pipefail
    f={{ quote(FILE) }}
    meta="$f"
    if [[ "$f" =~ ^corpus/\.cache/random/([^/]+)/([0-9]{4})\.mmd$ ]]; then
      meta="$f (family=${BASH_REMATCH[1]} case=${BASH_REMATCH[2]} seed=$((10#${BASH_REMATCH[2]} + 1)))"
    fi
    for engine in bin/emd-go bin/emd-rs; do
      if report="$("$engine" check --output-format json "$f")"; then continue; fi
      printf '%s\n%s\n' "acceptance: $engine check failed for $meta" "$report" >&2
      exit 1
    done

layered-random-check JOBS='2': build
    GOENV=off GOCACHEPROG='' go run ./tools/randgraph
    test "$(wc -l < corpus/.cache/random/layered.txt)" -eq 2000
    test "$(LC_ALL=C sort -u corpus/.cache/random/layered.txt | wc -l)" -eq 2000
    just _each _accept-one FILES=corpus/.cache/random/layered.txt JOBS={{ quote(trim_start_match(JOBS, 'JOBS=')) }}
    just parity FILES=corpus/.cache/random/layered.txt JOBS={{ quote(trim_start_match(JOBS, 'JOBS=')) }}
    echo "layered-random-check: 2000 accepted and parity-checked cases"

# Generate and verify 2000 random diagrams per layout family (14,000 total) through Go, Rust, and Lean
random-lean-parity JOBS='2' FAMILY='': build proofs
    #!/usr/bin/env bash
    set -euo pipefail
    jobs={{ quote(trim_start_match(JOBS, 'JOBS=')) }}
    selected={{ quote(trim_start_match(FAMILY, 'FAMILY=')) }}
    GOENV=off GOCACHEPROG='' go run ./tools/randgraph
    if [ -n "$selected" ]; then
      families=("$selected")
      GOENV=off GOCACHEPROG='' go run ./tools/randmanifest "$selected"
    else
      families=(layered sequence grid tree lanes chart railroad)
      GOENV=off GOCACHEPROG='' go run ./tools/randmanifest
    fi
    total=0
    for family in "${families[@]}"; do
      shard_start=$SECONDS
      manifest="corpus/.cache/random/${family}.txt"
      count="$(wc -l < "$manifest")"
      just _each _accept-one "FILES=$manifest" "JOBS=$jobs"
      just parity "FILES=$manifest" "JOBS=$jobs"
      just lean-parity "FILES=$manifest" "JOBS=$jobs"
      elapsed=$((SECONDS - shard_start))
      total=$((total + count))
      echo "random-lean-parity: shard ${family} passed (${count} distinct inputs in ${elapsed}s)"
    done
    echo "random-lean-parity: ${total} distinct inputs verified across ${#families[@]} shard(s)"

_validate-one FILE:
    #!/usr/bin/env bash
    set -uo pipefail
    f={{ quote(FILE) }}
    bin/emd-go check --output-format json "$f" >/dev/null 2>&1; status=$?
    case "$status" in 0) ;; 1) exit 0 ;; *) echo "validate: check failed with exit $status: $f"; exit 1 ;; esac
    for engine in bin/emd-go bin/emd-rs; do
      for profile in vector cell; do
        if verdict="$("$engine" layout --profile "$profile" "$f" 2>/dev/null | proofs/.lake/build/bin/geomcheck validate 2>&1)"; then
          test "$verdict" = "valid" && continue
          echo "validate: $engine $profile $f: $verdict" >&2
        else
          echo "validate: $engine $profile $f: pipeline exit $?: $verdict" >&2
        fi
        exit 1
      done
    done

# Probe _validate-one shell pipeline exit-status propagation across stand-in stages
validate-probe:
    GOENV=off GOCACHEPROG='' go run ./tools/verifygates

# Every layout dump of every accepted corpus file passes geomcheck validate
validate *ARGS:
    just _each _validate-one {{ ARGS }}

_lean-parity-one FILE:
    #!/usr/bin/env bash
    set -uo pipefail
    f={{ quote(FILE) }}
    meta="$f"
    if [[ "$f" =~ ^corpus/\.cache/random/([^/]+)/([0-9]{4})\.mmd$ ]]; then
      meta="$f (family=${BASH_REMATCH[1]} case=${BASH_REMATCH[2]} seed=$((10#${BASH_REMATCH[2]} + 1)))"
    fi
    geomcheck=proofs/.lake/build/bin/geomcheck
    bin/emd-go check --output-format json "$f" >/dev/null 2>&1; status=$?
    case "$status" in 0) ;; 1) exit 0 ;; *) echo "lean-parity: check failed with exit $status: $meta"; exit 1 ;; esac
    for profile in vector cell; do
      bin/emd-go layout --profile "$profile" "$f" >/dev/null 2>&1 || { echo "lean-parity: go layout fails: comparison=layout:$profile $meta"; exit 1; }
      cmp -s <(bin/emd-go layout --stage model --profile "$profile" "$f" 2>/dev/null | "$geomcheck" layout 2>/dev/null; echo "exit=$?") \
             <(bin/emd-go layout --profile "$profile" "$f" 2>/dev/null; echo "exit=$?") && continue
      echo "lean-parity: layout differs: comparison=layout:$profile $meta"
      exit 1
    done
    for charset in unicode ascii; do
      bin/emd-go render -e text --charset "$charset" --color never "$f" >/dev/null 2>&1 || { echo "lean-parity: go render fails: comparison=text:$charset $meta"; exit 1; }
      cmp -s <(bin/emd-go layout --stage model --profile cell "$f" 2>/dev/null | "$geomcheck" text --charset "$charset" 2>/dev/null; echo "exit=$?") \
             <(bin/emd-go render -e text --charset "$charset" --color never "$f" 2>/dev/null; echo "exit=$?") && continue
      echo "lean-parity: text differs: comparison=text:$charset $meta"
      exit 1
    done

# Lean reference output equals the Go output on every accepted corpus file
lean-parity *ARGS:
    just _each _lean-parity-one {{ ARGS }}

# Quality gates (hard constraints, no regression from the quality record) and dagre/ELK targets; accepts JOBS=<n>
quality *ARGS:
    #!/usr/bin/env bash
    set -euo pipefail
    jobs="$(just _jobs {{ ARGS }})"
    fixtures="$(mktemp)"
    trap 'rm -f -- "$fixtures"' EXIT
    GOENV=off GOCACHEPROG='' go run ./tools/quality -list > "$fixtures"
    EMD_BIN=bin/emd-go node tools/upstream-oracle/baseline.mjs "$fixtures" "$jobs"
    GOENV=off GOCACHEPROG='' go run ./tools/quality -emd bin/emd-go -jobs "$jobs"

# Sankey and treemap comparison against pinned D3 packages; fails when dependencies are absent
d3-check: build-go
    GOENV=off GOCACHEPROG='' EMD_REQUIRE_D3=1 EMD_BIN="{{ justfile_directory() }}/bin/emd-go" go test -v -count=1 -run '^TestD3Check$' ./internal/layout/chart/

alias quality-d3 := d3-check

# Format check on the staged content of Go and Rust files; the pre-commit hook runs it
staged-format:
    #!/usr/bin/env bash
    set -euo pipefail
    index="$(mktemp -d)"
    trap 'rm -rf -- "$index"' EXIT
    git ls-files -z -- '*.go' '*.rs' | git checkout-index -z --stdin --prefix="$index/"
    cd "$index"
    mapfile -t go_files < <(git -C "{{justfile_directory()}}" diff --cached --name-only --diff-filter=ACMR -- '*.go')
    mapfile -t rs_files < <(git -C "{{justfile_directory()}}" diff --cached --name-only --diff-filter=ACMR -- '*.rs')
    test "${#go_files[@]}" -eq 0 || test -z "$(gofmt -l "${go_files[@]}")"
    test "${#rs_files[@]}" -eq 0 || rustfmt --check --edition 2024 "${rs_files[@]}"

# Contributor loop: generated tables, Go and Rust checks, and parity on every tenth corpus file
check-fast:
    just gen-check
    just _go-gates
    just _rust-gates
    just parity KIND=flowchart FILES=corpus/flat-flowchart.txt SAMPLE=10

# Contrast for built-in themes, no hex colour literal in back-end code, SVG titles, config-key coverage
theme-check: build
    GOENV=off GOCACHEPROG='' go test -count=1 -run '^TestBuiltInThemeContrast$' ./internal/theme
    cargo nextest run --locked -p elegant-mermaid --all-features -E 'test(built_in_theme_contrast)'
    ! git grep -nE '#([0-9A-Fa-f]{3,4}|[0-9A-Fa-f]{6}|[0-9A-Fa-f]{8})\b' -- '*.go' '*.rs' ':!*_test.go' ':!*_gen.go' ':!*/gen/*' ':!tools/*' ':!**/tests/**' ':!**/tests.rs' ':!**/*_tests.rs'
    GOENV=off GOCACHEPROG='' go test -count=1 -run '^TestCorpusSVGTitles$' ./internal/svg
    cargo nextest run --locked -p elegant-mermaid --all-features -E 'test(corpus_svg_titles)'
    node tools/upstream-oracle/config-keys.mjs --missing spec/data/config-keys

# Run every gate whose subject exists, in order
verify:
    just gen-check
    just _go-gates
    just _rust-gates
    just validate-probe
    just markdown-paths
    just slop
    just proofs
    just model
    just oracle
    just parity
    just --no-deps markdown-parity
    just playground-wasm
    just --no-deps wasm-parity
    just --no-deps release-smoke
    just playground-check
    just --no-deps playground-build
    just pages-smoke
    just --no-deps playground-e2e
    just web-check
    just --no-deps web-e2e
    just --no-deps layered-random-check
    just --no-deps random-lean-parity
    just --no-deps kernel-diff
    just validate
    just lean-parity
    just quality
    just --no-deps d3-check
    just --no-deps theme-check
