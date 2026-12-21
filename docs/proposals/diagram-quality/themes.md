# Default theme study

[Proposal index](README.md) · [Playground design](playground.md)

![The same pipeline with current and trial node fills in light and dark mode](surfaces.svg)

The study holds node positions, stroke widths, type size and labels constant. It redraws the [pipeline](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/docs/examples/ci-pipeline.svg#L1-L19) with live text. Review colors here. Use actual engine output for approval.

## Choose and migrate the default

### T1 Trial neutral nodes and keep blue for routes

**P1 · Computed · [#69](https://github.com/gosuda/elegant-mermaid/issues/69)**. Use [Radix](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/data/palettes/radix.json#L102-L119) slate2 for light nodes and slateDark3 for dark nodes. The aim is to make connectors easier to follow. The tradeoff is weaker separation between the canvas and node interiors. The outline now does more of that work.

| Token | Light | Dark | Treatment |
| --- | --- | --- | --- |
| Canvas | `#fcfcfd` | `#111113` | Keep |
| Node surface | `#f9f9fb` | `#212225` | Replace `#e6f4fe` and `#0d2847` in the trial |
| Text | `#1c2024` | `#edeef0` | Keep |
| Secondary text | `#60646c` | `#b0b4ba` | Keep |
| Outline | `#80838d` | `#777b84` | Keep |
| Connector | `#0d74ce` | `#70b8ff` | Keep |
| Focus and selection | `#0588f0` | `#3b9eff` | Keep |

Ratios below are against the node surface. They use the [integer rules](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/themes.md#L180-L190) and round down to two decimals for display. Compare unrounded values with the thresholds.

| Role | Current light | Trial light | Current dark | Trial dark | Minimum |
| --- | ---: | ---: | ---: | ---: | ---: |
| Text | 14.62 | 15.58 | 12.81 | 13.70 | 4.5 |
| Secondary text | 5.29 | 5.64 | 7.14 | 7.63 | 4.5 |
| Outline | 3.37 | 3.59 | 3.50 | 3.75 | 3 |
| Connector | 4.25 | 4.53 | 7.07 | 7.56 | 3 |
| Focus | 3.23 | 3.45 | 5.32 | 5.69 | 3 |

The current colors already clear these thresholds. The [calculation](checks.md#contrast-after-tinting-and-stroke-substitution) also shows why the trial needs a visual test. Canvas to node contrast drops from 1.09 to 1.02 in light mode and from 1.26 to 1.18 in dark mode. Check whether readers can still follow a path through nested groups at the default scale. The darker light-mode candidate slate3 drops series 3 to 2.97 and changes the [stroke substitutions](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/themes.md#L99-L114). Slate2 gives 3.21 and preserves them.

**Pass when** the trial keeps the status and series substitutions on both surfaces. Inspect nested groups, a long sequence, the pipeline and a twelve-series chart at actual size, in grayscale and in both modes. Keep the current default if nodes become harder to distinguish. Require unchanged layout dumps and uncolored text bytes.

### T2 Preserve named outputs across a default change

**P1 · Design · [#78](https://github.com/gosuda/elegant-mermaid/issues/78)**. The [contract](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/themes.md#L23-L49) assigns fixed colors to named themes. Start the trial in the playground behind an explicit choice. Before promotion, register `neutral-light` and `neutral-dark` as distinct names. The upstream name `neutral` already exists. Keep `elegant-light` and `elegant-dark` byte-stable.

Coordinate the registry count, CLI help, terminal cycling, generated tokens, share validator, documentation and examples. Preserve the [old missing-theme link default](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/share.ts#L111-L135). A CLI default change needs an announced compatibility release and a migration command such as `emd render -t elegant-light -e svg input.mmd`.

**Pass when** an old link, an explicit old CLI theme and a pinned library export match their previous bytes under the same renderer. New links store the resolved name. A system preference change affects only automatic views. Leave the CLI default unchanged during the trial.

### T3 Make the source of the theme visible

**P1 · Source and observation · [#78](https://github.com/gosuda/elegant-mermaid/issues/78)**. [Open the example](https://gosuda.github.io/elegant-mermaid/#s=RY7LDoIwFAV_pTlr-gNdaHxsTFxh4gaIqe0FGsstgeIjwL8bNMbtnEnmjOg7AwUpZc4mcOkqlbMQsaaGlCBPleYore5uOX-k0oeHqXUXxTFdzE124HaIhZByJbbjWXtn1_OybBc0vaifxC476TsVf8phEvsspbvrqUCC0EaoEZ8sFH5d76o6IsFVm1vVhYEtFA_eJ1gu9BShMLAzwRISNPp5eTgb6680z28). With elegant-light selected, dark frontmatter produced a light diagram. [The playground](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/options.ts#L10-L18) sends an explicit option, so this alone cannot establish a library bug. The [registry](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/data/config-keys/common.json#L242-L255) marks both theme fields as honored. Trace the [Go effective values](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/syntax/config_effective.go#L12-L51) and [Rust configuration](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/crates/elegant-mermaid/src/config.rs#L13-L20) through final paint.

Separate an omitted option from an explicit one. Reconcile [config merging](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/config.md#L77) with [CLI defaults](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/cli.md#L65-L66). Prefer explicit render choice, then effective document configuration, then the format default. Add “From document” and identify active overrides.

**Pass when** the no-override CLI and library case honors valid dark frontmatter, explicit light wins, misspellings report the documented error, and a `base` color override affects the intended stroke and arrowhead. Compare final SVG and PNG. Preserve the ability to pin a shared link.

### T4 Generate one catalog for selection and sharing

**P2 · Source · [#78](https://github.com/gosuda/elegant-mermaid/issues/78)**. The [picker](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/defaults.ts#L3-L13) and [link validator](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/share.ts#L111-L135) use nine names. [The CLI test](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/cli/themes_test.go#L72-L83) iterates all twenty. Expose separate groups for the nine contrast-tested names and [eleven upstream names](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/themes.md#L116-L138). Generate the options and validation data from the same versioned inputs.

**Pass when** every supported name completes select → share → decode → render in both engines. Reject unknown names. Keep upstream choices outside the built-in contrast claim and maintain the documented terminal cycle.

## Test the color that reaches the reader

### T5 Put a contrast plate behind low-contrast Git branch labels

**P1 · Source and computed · [#76](https://github.com/gosuda/elegant-mermaid/issues/76)**. [The painter](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/layout/lanes/gitgraph_paint.go#L53-L74) emits a line before the tinted card, visible in the [stored SVG](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/docs/examples/release-history.svg#L19-L27). The [Go](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/scenelink/contrast.go#L19-L41) and [Rust](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/crates/elegant-mermaid/src/theme/mod.rs#L146-L176) checks inspect the first item for the card. Nord foreground `#eceff4` on the index-0 tint `#5e7281` gives 4.33. Across nine built-ins and twelve theoretical branch indices, 15 of 108 foreground/tint pairs need a plate. This counts possible pairs.

Associate each label with the card under it. Preserve paint order. **Pass when** the first branch of `release-history.mmd` in Nord receives a plate before the label in font SVG, path SVG and PNG. The light control needs none. Preserve label position and cell bytes.

### T6 Make line series distinct after fallback

**P1 · Computed · [#76](https://github.com/gosuda/elegant-mermaid/issues/76)**. [Series styling](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/layout/chart/xy_scene.go#L30-L33) cycles three dash patterns. In elegant-light, series 0 and 6 both become solid `#0d74ce` after fallback. Add point symbols at measured intervals and use the same assignment in the [legend](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/layout/chart/xy_scene.go#L195-L221).

**Pass when** seven crossing traces remain identifiable in grayscale and twelve default series have distinct dash and marker combinations. Include a one-point series, missing values and a hidden legend. Preserve data coordinates.

### T7 Check thin Sankey paths after opacity

**P2 · Computed design target · [#76](https://github.com/gosuda/elegant-mermaid/issues/76)**. The [raster contract](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/render-raster.md#L25) and [SVG styles](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/svg/svg.go#L405-L436) use a 40% tint. On an unobstructed canvas after stroke fallback, 12 of 12 light and 11 of 12 dark series fall below 3. The light fallback becomes `#9cc6ea` at 1.75. The existing rule exempts fills, so this is a proposed legibility target.

Trial a contrasting centerline clipped to the ribbon. Retain width as the quantity encoding. **Pass when** a thin path is traceable at 100%, its center ink reaches 3 against the canvas and no stroke increases the flow width. Compare thin, wide and overlapping paths in SVG and PNG.

### T8 Assess terminal colors after conversion

**P2 · Computed · [#83](https://github.com/gosuda/elegant-mermaid/issues/83)**. The [ANSI conversion](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/cells/colour.go#L68-L117) maps the light connector to index 6, nominally `#00cdcd`, at 1.92 against `#fcfcfd`. Check contrast after mapping. Prefer a legible neighboring entry or terminal foreground when a pair fails. The actual terminal palette is user-controlled.

**Pass when** the reference ANSI16 and ANSI256 palettes meet the simulation targets or use default foreground. Verify glyphs, row resets, truecolor and color-off output. Never query the terminal for this check.

### T9 Isolate styles when exported SVGs share a page

**P2 · Source · [#81](https://github.com/gosuda/elegant-mermaid/issues/81)**. [IDPrefix](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/render-svg.md#L12-L21) separates IDs, but [style selectors](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/svg/svg.go#L115-L145) such as `.emd-bg` remain global in a shared inline document. The [web embed](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/web/src/view.ts#L118-L123) already uses a shadow root. Scope prefixed exports to their own SVG root. Keep the unprefixed standalone format stable.

**Pass when** two inline SVGs with distinct prefixes and opposite themes retain computed text, background, marker colors and accessible names in either insertion order. Include prefixes that need CSS escaping and a shadow-root control.

## Reproduce the calculations

Read [themes.json](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/data/themes.json) and substitute only the two trial surfaces. Convert each sRGB channel to a rounded 16-bit linear value. Compute `Y = floor((2126R + 7152G + 722B) / 10000)`. Compare `(Yhigh + 3277) / (Ylow + 3277)`. For a tinted channel use `floor((2 × color + 3 × background + 2) / 5)` before conversion. For T5 use the series fill directly. For T7 apply the stroke fallback first. Anti-aliasing and overlapping marks still need output review.
