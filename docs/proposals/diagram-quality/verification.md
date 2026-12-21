# Strengthen verification and release checks

[Proposal index](README.md) · [Layout work](layout.md)

Test the failure that each check promises to catch. Keep independent jobs running after another job fails. Follow the [maintainer rules](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/AGENTS.md#L5-L35) when introducing a gate. Include the recipe and its `verify` invocation in the same change.

### V1 Check the geometry pipeline exit status

**P1 · Shell probe · [#71](https://github.com/gosuda/elegant-mermaid/issues/71)**. [#77](https://github.com/gosuda/elegant-mermaid/pull/77) fixed this check. [The original recipe](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/Justfile#L303-L315) enabled `pipefail` but continued on the word `valid` without checking the assignment's exit status. A [Bash check with temporary stand-ins](checks.md#reproduce-the-geometry-check-with-bash) produced the following results. It sent a complete payload and an exact verdict. It did not run the native layout engine or Lean.

| Layout exit | Validator exit | Text | Before the fix | After the fix |
| ---: | ---: | --- | --- | --- |
| 0 | 0 | valid | Accept | Accept |
| 2 | 0 | valid | Accept | Fail |
| 0 | 2 | valid | Accept | Fail |

The [merged recipe](https://github.com/gosuda/elegant-mermaid/blob/107fc35171d9edef063f19d0cc516d3da1bf5b4b/Justfile#L303-L319) checks pipeline status before accepting the exact verdict. It keeps the skip for check exit 1 on rejected diagrams. **Pass when** both nonzero rows fail with engine, profile and path, an invalid verdict with exit zero fails and the valid control succeeds.

### V2 Run the random families through Lean

**P1 · Source · [#86](https://github.com/gosuda/elegant-mermaid/issues/86)**. [The specification](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/lean-reference.md#L68-L83) calls for 2,000 cases each across seven families. [The generator](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/tools/randgraph/gen/gen.go#L9-L32) defines them. [The random recipe](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/Justfile#L295-L301) checks the layered list with native parity. [The full recipe](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/Justfile#L393-L417) invokes Lean without passing the generated lists.

Shard by family. Check exact case IDs 0000 through 1999 and successful parsing before comparing both layout profiles and both cell charsets. Feed each manifest through `FILES`. **Pass when** reports account for all 14,000 distinct inputs, a missing or repeated ID fails, and one deliberately changed Lean outcome fails the correct shard. Keep the negative control out of the committed reference.

### V3 Compare Sankey and treemap coordinates with D3

**P1 · Source · [#87](https://github.com/gosuda/elegant-mermaid/issues/87)**. [Rule charts-125](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/layout/charts.md#L461-L463) names `d3-check` for both kinds. [The recipe](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/Justfile#L359-L361) runs a treemap test alone and [that test](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/layout/chart/treemap_d3_test.go#L32-L42) can skip if dependencies are absent. Reuse the [D3 oracle](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/tools/upstream-oracle/d3.mjs#L56-L82). Make one recipe name authoritative across spec, CI and local verification.

**Pass when** the required job reports nonzero compared counts for both kinds, identifies each documented sort tie and fails on missing dependencies. A 64-unit delta passes and a 65-unit delta fails. Preserve the existing exception rule.

### V4 Check that documented recipes actually exist

**P2 · Source · [#87](https://github.com/gosuda/elegant-mermaid/issues/87)**. [The allowed names](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/tools/specgen/check.go#L17-L23) include `d3-check`. [The reference checker](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/tools/specgen/check.go#L137-L147) recognizes that string independently of whether the Justfile implements it. Compare cited recipe names with the parsed recipe inventory, retaining explicit exclusions for private helpers.

**Pass when** deleting or renaming a referenced recipe fails with its spec location. A legitimate alias resolves. A prose mention outside a requirement remains harmless. Keep this check separate from whether a specific test ran.

### V5 Compare all observable WebAssembly results

**P1 · Source · [#82](https://github.com/gosuda/elegant-mermaid/issues/82)**. The [four-way script](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/scripts/wasm-parity.mjs#L212-L242) samples files and includes configured fixtures. [The adapters](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/scripts/wasm-parity.mjs#L120-L145) send empty options, compare status and bytes, and collapse native exits to booleans. Extend the small fixture suite using the [response contract](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/wasm-interface.md#L34-L60).

Include a dark SVG with a background override, a lint policy, a safe fix followed by a no-op, a known rejection and version output. Compare diagnostic codes and spans against native JSON for the applicable source. Compare applied counts between the WASM engines and with hand-written expectations for the fix cases.

**Pass when** changing only one diagnostic span or the applied count breaks the check. A native child terminated by a signal must fail the harness even for rejected input. Preserve the existing corpus sample.

### V6 Test the artifact that Pages will publish

**P1 · Source · [#88](https://github.com/gosuda/elegant-mermaid/issues/88)**. [Pages](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/.github/workflows/pages.yml#L54-L74) builds under `/elegant-mermaid` and uploads the output. [Browser verification](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/.github/workflows/verify.yml#L458-L473) runs separately. Serve the built directory at the deployment prefix before upload. Reuse the [versioned engine URL assertions](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/tests/playground.spec.ts#L175-L202).

**Pass when** a fresh visit loads the selected engine, Compare loads both, a gallery link restores source and a retry recovers a failed request. A missing WASM file must stop upload. Run the short recovery path in Firefox and WebKit on schedule in addition to Chromium. Retain the existing Depot runners.

### V7 Measure contrast after compositing

**P2 · Source · [#76](https://github.com/gosuda/elegant-mermaid/issues/76)**. [The color parser](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/tests/playground.spec.ts#L1193-L1203) treats unrecognized notation as transparent. [The checks](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/tests/playground.spec.ts#L1243-L1271) select direct text children and use raw foreground and border colors. Include nested editor text and resolve alpha against the painted background. Report unsupported color syntax explicitly.

**Pass when** a low-opacity dark label over a light surface and a low-contrast nested editor token both fail. A fully opaque control passes. Check light and dark modes, stale output, focus and disabled controls separately. Keep the engine palette tests independent.

### V8 Verify the installed release against its advertised commands

**P1 · Source · [#88](https://github.com/gosuda/elegant-mermaid/issues/88)**. The [README](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/README.md#L865-L875) distinguishes a published 0.1.0 package with fewer commands from source. The checked-in [Go version](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/version.go#L3-L4), [Cargo workspace](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/Cargo.toml#L9-L12) and [Rust CLI](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/crates/elegant-mermaid-cli/src/main.rs#L52-L54) also say 0.1.0. The [WASM version](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/crates/elegant-mermaid-wasm/src/ops.rs#L21-L26) reads package metadata. This comparison concerns the pinned tree and README. It does not establish current registry contents.

Use one release version input and verify the packed candidate in a clean directory. Run the documented check, lint, explain, text, PNG and SVG paths examples. Compare reported versions across native, launcher and WASM. Align the [Pages pnpm setting](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/.github/workflows/pages.yml#L43-L49) and [package declaration](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/package.json#L6) or verify the effective tool version explicitly.

**Pass when** every advertised command succeeds from the installed artifact and every version agrees. A stale launcher or missing format blocks the release check. The smoke test must work without publishing.
