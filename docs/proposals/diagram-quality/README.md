# Diagram correctness, playground and theme proposals

Make diagrams trustworthy at a glance and give authors enough space to read the result while they edit. Start with [#64](https://github.com/gosuda/elegant-mermaid/issues/64). Both engines agree that the example has one order per customer, while the source permits many orders per customer.

This is a proposal against [6ca1236](https://github.com/gosuda/elegant-mermaid/commit/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3) on December 21, 2026. No runtime behavior, defaults, reference output or CI settings change here.

[Run the four checks](checks.md) to reproduce the geometry, editor, color and layout findings. The commands use Bash and Node.js. They work without rebuilding the engines.

[Follow the implementation checklist](https://github.com/gosuda/elegant-mermaid/issues/89) · [Find an issue by proposal](#implementation-issues)

## First six decisions

| Order | Work | Why it matters | Try it |
| ---: | --- | --- | --- |
| 1 | [#64](https://github.com/gosuda/elegant-mermaid/issues/64) Restore ER cardinality | Both endpoints carry the other side's count. | [Open and select Text](https://gosuda.github.io/elegant-mermaid/#s=JctBCsIwEAXQqwx_nV4gW9ulFKruBBnTIQmmSUkTFNLeXcT9ew1bNtCQ3Hu2mZd7JDrdLtfxPEy0712XGo1TP0ykaQ1sZINCWgt0Q3GyyC8HsRxLF7x1BQpPNi-bU40zdKwhKBjHeZMCjRq9SbNAYeHP4-3n4v7oOL4) |
| 2 | [#65](https://github.com/gosuda/elegant-mermaid/issues/65) Preserve class counts | The relation name survives but both counts disappear. | [Open class diagram](https://gosuda.github.io/elegant-mermaid/#s=Jco9CgIxEAbQqwxfKVnRNoUg2HiHgIyzIQlmJ5IfV1j27ha--m1oVWAhmVu7JQ6VF6dEV5EytJPD2YGm6UIOp-Px4EB3_ZQkniyVVRsMyrvDbujRLx4WPvvA2qecQuwweLK8Qi1DZ1gdORtI5Np8h8XQJGX2MFj4-1jT3OM_7fsP) |
| 3 | [#66](https://github.com/gosuda/elegant-mermaid/issues/66) Stack event names | Two same-day names overlap at 100%. Text drops one. | [Open and enlarge](https://gosuda.github.io/elegant-mermaid/#s=Xc7BasMwEATQX1n2LIFlctI59FRDyc0QCBtpsURlychrOxDy70UEWuhtmHmHeeJaHVqcKItcM4An4Y9SZxIYx3HUw6DP5zas7CSWDBdOTCu36qvyQpXBLgr6zpx0Z3RnWvZtvvAe-QC7cxUFu_lDxih4m0_asgu_pv9vUGFZBO0TJfDMaJETt7M6xSkIKryT-55q2bJHm7eUFLpAdWVBi1uOrnhGhTM9bkf0Et7o9foB) |
| 4 | [#67](https://github.com/gosuda/elegant-mermaid/issues/67) Respect node outlines | A decision and data store look like ordinary steps. | [Open flowchart](https://gosuda.github.io/elegant-mermaid/#s=Jc3NCgIhGEbhW5F3peDcgIuiv12rBtpUhKmNkqPhfDLBMPceTcsHDpwJQzFQeMY8Gq8LsePpmhjb8JZ0IcGaZsW201nHYNfzot2Ft5SLE7eFe84PyQoBifwmqAnkXe-g4KLrdKImhs4TJB7avLqSa7JQqcYo8TsOjqBQUzDZOkj0-nMfgyX_j-b5Cw) |
| 5 | [#68](https://github.com/gosuda/elegant-mermaid/issues/68) Open one preview | The sample pipeline grew from 351 to 730 CSS pixels wide when I selected one engine. | [Compare Both with Rust](https://gosuda.github.io/elegant-mermaid/#s=TY7BTsMwEER_ZTXn5Ad8QCJtOXFA6dFEyDhb28K1I3utgpr-O0q4cJw3T6O5oxYLhUvMN-tNEXod3xPRs35r1U_U90806LElEq5Sp60bNrouptaVDnpoIc7_-MWEuNJRj7zkIrTFVngXDvvcSZ-tSTs47eBFH3mJ-YckUxXjQnITOuRFoO4Qz1eGAkd2Jkkfg_OCDp_GfrmSW5qhUouxw_a_skChpWDzzOhwNd8ftzCL_5Mej18) |
| 6 | [#69](https://github.com/gosuda/elegant-mermaid/issues/69) Trial neutral surfaces | Keep blue for routes and focus. Test the weaker fill separation before switching defaults. | [Review both schemes](themes.md) |

![Proposed single-engine editing view](workspace.svg)

The mockup shows a proposed editor state. The actual playground still defaults to Both. The [theme study](themes.md) compares the existing and proposed node fills at the same scale.

## Work by subsystem

The 60 proposals are grouped into 23 implementation issues. Each proposal links to its issue. Select a proposal ID in the [issue table](#implementation-issues) to read its evidence and acceptance criteria.

| Area | IDs | Count | Start with |
| --- | --- | ---: | --- |
| [Diagram meaning](meaning.md) | D1–D7 | 7 | Verify the authored endpoints independently of engine parity. |
| [Playground](playground.md) | U1–U10 | 10 | Use the full preview width and preserve one-action comparison. |
| [Recovery](recovery.md) | R1–R10 | 10 | Protect the editor from late fix replies and partial responses. |
| [Color and defaults](themes.md) | T1–T9 | 9 | Fix contrast on Git branch cards while the trial runs. |
| [Layout](layout.md) | L1–L6 | 6 | Measure cost components and try one bounded port order. |
| [CLI, viewer and library](cli.md) | C1–C10 | 10 | Reject repeated stdin before applying fixes. |
| [Verification and releases](verification.md) | V1–V8 | 8 | Verify coverage for generated cases and chart comparisons. |

P0 identifies the reproduced reversal of meaning. P1 covers the next correctness and usability work. P2 covers follow-up refinements and behavior changes that need a contract decision. Priority describes impact. The evidence label describes confidence.

## Implementation order

1. **Protect correctness.** Start with D1. [#77](https://github.com/gosuda/elegant-mermaid/pull/77) added the V1 pipeline status check. Use the [stored ER example](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/docs/examples/store-schema.txt#L1-L17) and independent upstream comparison before regenerating project output. Take C1 and R1–R4 in parallel with the diagram fixes.
2. **Restore the missing visual information.** Implement D2, D3 and D4 as separate changes. Add a negative control for each. Keep current results readable during edits with R5 and R6 before adding U7 export.
3. **Make the first view readable.** Land U1 with updated asset tests and failure recovery. Follow with U2–U6. Test T1 independently from layout changes. T2 and T3 must settle compatibility before any default switch.
4. **Improve routing with evidence.** Establish L5 and L6 before comparing L1–L4. Most current exceptions have zero crossings. Track readability and cost together. Add V2, V3 and V5 as independent checks.

Keep Go and Rust output changes in the same commit. Update the affected specification and Lean reference when required. Follow the [repository gates](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/AGENTS.md#L5-L35). Preserve the independent upstream comparisons. A proposal that fails its acceptance test stays open.

## Implementation issues

The [checklist](https://github.com/gosuda/elegant-mermaid/issues/89) tracks progress. Each issue below groups related changes. The proposal numbers link to the individual checks.

| Issue | Proposals | First check or dependency |
| --- | --- | --- |
| [#64](https://github.com/gosuda/elegant-mermaid/issues/64) ER endpoints | [D1](meaning.md#d1-keep-the-er-markers-on-the-correct-entities) | Check asymmetric markers against the authored sides. |
| [#71](https://github.com/gosuda/elegant-mermaid/issues/71) Geometry gate | [V1](verification.md#v1-check-the-geometry-pipeline-exit-status) | Implemented in [#77](https://github.com/gosuda/elegant-mermaid/pull/77). See the [shell reproduction](checks.md#reproduce-the-geometry-check-with-bash). |
| [#72](https://github.com/gosuda/elegant-mermaid/issues/72) Editor fixes | [R1](recovery.md#r1-report-only-fixes-that-reached-the-editor), [R2](recovery.md#r2-reject-incomplete-fix-responses-before-replacing-text), [R3](recovery.md#r3-keep-malformed-diagnostics-distinct-from-zero-diagnostics), [R4](recovery.md#r4-validate-edit-spans-before-mapping-them-into-the-editor), [U5](playground.md#u5-make-problems-take-space-only-when-useful) | Type B before a fix for A returns. Preserve source and undo. |
| [#74](https://github.com/gosuda/elegant-mermaid/issues/74) CLI operands | [C1](cli.md#c1-reject-repeated-stdin-before-applying-any-fix), [C2](cli.md#c2-process-a-file-once-across-overlapping-roots), [C3](cli.md#c3-align-bare-extension-filenames) | Reject duplicate stdin before writing any file. |
| [#65](https://github.com/gosuda/elegant-mermaid/issues/65) Class counts | [D2](meaning.md#d2-draw-class-counts-near-each-endpoint) | Place both counts independently of the relation name. |
| [#66](https://github.com/gosuda/elegant-mermaid/issues/66) Gantt markers | [D3](meaning.md#d3-give-same-date-gantt-events-separate-rows) | Preserve both names on one date. |
| [#67](https://github.com/gosuda/elegant-mermaid/issues/67) Flowchart outlines | [D4](meaning.md#d4-draw-the-shape-the-author-selected) | Check ports against the decision and storage outlines. |
| [#73](https://github.com/gosuda/elegant-mermaid/issues/73) Worker recovery | [R5](recovery.md#r5-mark-the-old-preview-as-soon-as-input-changes), [R6](recovery.md#r6-distinguish-engine-trouble-from-source-errors), [R7](recovery.md#r7-bound-work-queued-by-rapid-editing), [R8](recovery.md#r8-recover-a-worker-that-stops-after-loading), [R10](recovery.md#r10-let-explanations-recover-after-a-transient-error) | Hold a ready worker silent. Keep the healthy peer usable. |
| [#76](https://github.com/gosuda/elegant-mermaid/issues/76) Color after painting | [T5](themes.md#t5-put-a-contrast-plate-behind-low-contrast-git-branch-labels), [T6](themes.md#t6-make-line-series-distinct-after-fallback), [T7](themes.md#t7-check-thin-sankey-paths-after-opacity), [V7](verification.md#v7-measure-contrast-after-compositing) | Check the Nord card before changing defaults. |
| [#68](https://github.com/gosuda/elegant-mermaid/issues/68) One preview | [U1](playground.md#u1-start-with-one-full-width-preview) | Keep a switch to the second engine on failure. |
| [#79](https://github.com/gosuda/elegant-mermaid/issues/79) Accessible workspace | [U2](playground.md#u2-put-engine-controls-and-format-controls-together), [U3](playground.md#u3-make-source-and-output-reachable-on-narrow-screens), [U4](playground.md#u4-put-the-scale-next-to-the-preview), [U8](playground.md#u8-describe-the-diagram-in-the-image-alternative) | Build on [#68](https://github.com/gosuda/elegant-mermaid/issues/68). Test narrow screens and keyboard navigation. |
| [#80](https://github.com/gosuda/elegant-mermaid/issues/80) Starter gallery | [U6](playground.md#u6-use-teaching-examples-as-starters), [U10](playground.md#u10-restore-the-gallery-position-after-editing) | Preserve notices and restore context after Back. |
| [#81](https://github.com/gosuda/elegant-mermaid/issues/81) Sharing and export | [R9](recovery.md#r9-expire-fallback-links-and-late-copy-confirmations), [U7](playground.md#u7-export-the-exact-result-on-screen), [T9](themes.md#t9-isolate-styles-when-exported-svgs-share-a-page) | Use [#73](https://github.com/gosuda/elegant-mermaid/issues/73) to distinguish current and stale bytes. |
| [#82](https://github.com/gosuda/elegant-mermaid/issues/82) Comparison | [U9](playground.md#u9-explain-exactly-what-differs), [V5](verification.md#v5-compare-all-observable-webassembly-results), [C5](cli.md#c5-let-go-callers-obtain-layout-diagnostics) | Surface differences in severity, spans and edits. |
| [#69](https://github.com/gosuda/elegant-mermaid/issues/69) Neutral trial | [T1](themes.md#t1-trial-neutral-nodes-and-keep-blue-for-routes) | Compare the same diagrams at the same scale. |
| [#78](https://github.com/gosuda/elegant-mermaid/issues/78) Theme resolution | [T2](themes.md#t2-preserve-named-outputs-across-a-default-change), [T3](themes.md#t3-make-the-source-of-the-theme-visible), [T4](themes.md#t4-generate-one-catalog-for-selection-and-sharing) | Settle precedence and old-link compatibility before promotion. |
| [#83](https://github.com/gosuda/elegant-mermaid/issues/83) Monochrome output | [D5](meaning.md#d5-pair-every-pie-category-with-its-share), [D6](meaning.md#d6-retain-combined-gantt-statuses), [D7](meaning.md#d7-show-journey-scores-as-digits), [C4](cli.md#c4-keep-text-files-reproducible-across-terminals), [T8](themes.md#t8-assess-terminal-colors-after-conversion) | Read values and statuses with color off. |
| [#85](https://github.com/gosuda/elegant-mermaid/issues/85) Markdown viewer | [C6](cli.md#c6-report-diagnostics-at-markdown-host-positions), [C7](cli.md#c7-handle-the-last-fence-disappearing), [C8](cli.md#c8-honor-navigation-before-the-first-result), [C9](cli.md#c9-detect-a-worker-that-exits-without-a-reply), [C10](cli.md#c10-make-the-last-diagnostic-reachable-at-minimum-size) | Replay navigation before the first render and after reload. |
| [#75](https://github.com/gosuda/elegant-mermaid/issues/75) Cost reports | [L5](layout.md#l5-explain-expensive-diagrams-that-have-no-crossings), [L6](layout.md#l6-surface-regressions-hidden-by-aggregate-improvements) | Isolate zero-crossing cases before changing routes. |
| [#84](https://github.com/gosuda/elegant-mermaid/issues/84) Routing trials | [L1](layout.md#l1-reduce-crossings-at-reciprocal-hubs), [L2](layout.md#l2-separate-repeated-transition-captions-by-route-identity), [L3](layout.md#l3-shorten-paths-through-swimlane-boundaries), [L4](layout.md#l4-shrink-return-lanes-with-mixed-label-widths) | Compare named outliers with [#75](https://github.com/gosuda/elegant-mermaid/issues/75) and retain the original on ties. |
| [#86](https://github.com/gosuda/elegant-mermaid/issues/86) Lean coverage | [V2](verification.md#v2-run-the-random-families-through-lean) | Count unique family and case pairs. |
| [#87](https://github.com/gosuda/elegant-mermaid/issues/87) D3 coverage | [V3](verification.md#v3-compare-sankey-and-treemap-coordinates-with-d3), [V4](verification.md#v4-check-that-documented-recipes-actually-exist) | Require both chart families and a real recipe. |
| [#88](https://github.com/gosuda/elegant-mermaid/issues/88) Release checks | [V6](verification.md#v6-test-the-artifact-that-pages-will-publish), [V8](verification.md#v8-verify-the-installed-release-against-its-advertised-commands) | Test the exact artifacts that would ship. |

## What the evidence covers

- **Reproduced or measured** means a direct observation in the deployed Chrome playground. The [sample check](playground.md#sample-check-on-december-21-2026) covers all 33 choices. Width measurements cover one desktop viewport.
- **Probe** means a focused test of selected TypeScript modules or shell semantics with controlled inputs. The worker failures were simulated.
- **Recorded or computed** means a calculation from the committed fixture record or palettes. No fresh full-corpus timing or quality run is implied.
- **Source** follows a control path in the pinned revision. **Design** and **policy change** are proposals for behavior. Acceptance tests remain work for the implementation PRs.

The playground links carry the example source and options. They use the current deployed engines, so results can change after a release. Source and fixture links stay pinned to the reviewed revision.
