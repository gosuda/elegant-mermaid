# Give the diagram room

[Proposal index](README.md) · [Engine and editor reliability](recovery.md) · [Theme study](themes.md)

![Proposed editor with one preview, a collapsed problems panel and a Compare action](workspace.svg)

The drawing is a design study. It uses the pipeline with short source IDs and the trial light surface. The illustration uses live text and approximate paths. Keep it separate from engine goldens.

## First view

### U1 Start with one full-width preview

**P1 · Measured · [#68](https://github.com/gosuda/elegant-mermaid/issues/68)**. [Open the pipeline](https://gosuda.github.io/elegant-mermaid/#s=TY7BTsMwEER_ZTXn5Ad8QCJtOXFA6dFEyDhb28K1I3utgpr-O0q4cJw3T6O5oxYLhUvMN-tNEXod3xPRs35r1U_U90806LElEq5Sp60bNrouptaVDnpoIc7_-MWEuNJRj7zkIrTFVngXDvvcSZ-tSTs47eBFH3mJ-YckUxXjQnITOuRFoO4Qz1eGAkd2Jkkfg_OCDp_GfrmSW5qhUouxw_a_skChpWDzzOhwNd8ftzCL_5Mej18). In desktop Chrome at 1363 × 936 CSS pixels, the image had a natural size of 730 × 128. Each [side-by-side pane](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/routes/+page.svelte#L1022-L1035) displayed it at 351 × 62. Selecting Rust gave 730 × 128. Enlarge already works. The problem is the first view.

Start with Rust because the browser package already [shares its engine with the playground](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/assets.ts#L13-L17). Keep Go selectable. Start the other worker when the user chooses Compare. Retain one-click recovery if the first engine fails. The cost is that a fresh load checks only one implementation. Show the active engine and make no parity claim in that state.

**Pass when** a fresh visit requests one engine and displays the pipeline at natural size at the measured viewport. Compare starts the second engine once with the same document. Extend the [existing URL test](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/tests/playground.spec.ts#L175-L202) to cover both stages. Switching modes preserves the tab, options, focus and undo history.

### U2 Put engine controls and format controls together

**P2 · Design · [#79](https://github.com/gosuda/elegant-mermaid/issues/79)**. The [toolbar](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/routes/+page.svelte#L614-L650) puts Charset beside Theme even on SVG, while [the engine group](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/routes/+page.svelte#L717-L755) consumes another row. Move engine choice to the output header, show Charset on Text, and keep the local-processing notice in the top bar. Retain the gallery and embed instructions under clearly named links.

**Pass when** a 1280 × 720 viewport shows the initial diagram and the first editable line together. Switching to SVG and back restores the chosen charset. Keep arrow-key tab selection, visible focus and a usable wrapped layout at 200% zoom.

### U3 Make source and output reachable on narrow screens

**P1 · Design · [#79](https://github.com/gosuda/elegant-mermaid/issues/79)**. The [single-column layout](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/routes/+page.svelte#L913-L926) puts a [60vh editor](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/Editor.svelte#L33-L40) and Problems above the output. Use a small Source / Preview switch below 1024 px. Preserve the mounted editor, caret and scroll position. Keep the output tablist within Preview.

**Pass when** the user can type, see the result and return to the same line with one action each way. Test 320, 390 and 768 px widths with an open keyboard, a long error list and a large SVG. A diagnostic returns focus to its span. No page-level horizontal scroll. Replace the [old stacking expectation](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/tests/playground.spec.ts#L1014-L1040) deliberately.

### U4 Put the scale next to the preview

**P2 · Design · [#79](https://github.com/gosuda/elegant-mermaid/issues/79)**. The [inline image](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/EnginePane.svelte#L168-L187) silently shrinks to fit. Show intrinsic dimensions and the displayed scale. Center small diagrams. Use the existing [Fit, 100% and 200% controls](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/DiagramDetail.svelte#L10-L48) for closer inspection. Keep the start of overflowing diagrams reachable.

**Pass when** the 351 px pipeline reports about 48% and the natural-width version reports 100%. Enlarge must still preserve focus, close on a new revision and avoid scaling the exported file. Test a tall ER chart and an extra-wide Gantt.

### U5 Make Problems take space only when useful

**P2 · Reproduced · [#72](https://github.com/gosuda/elegant-mermaid/issues/72)**. On the clean starter, the panel showed zero problems and an enabled Fix all safe issues button. [Its condition](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/routes/+page.svelte#L101-L104) checks readiness and a pending fix. Collapse a settled empty panel to its count. Enable Fix all only with current diagnostics that offer a safe edit. Never turn a failed check into a clean count.

**Pass when** a clean result, an unsafe suggestion alone and a pending lint request disable the button. A new error exposes its summary without taking focus. F8 opens the selected problem. A safe fix remains available through the keyboard.

## Examples and output

### U6 Use teaching examples as starters

**P1 · Reproduced · [#80](https://github.com/gosuda/elegant-mermaid/issues/80)**. In the [sample list](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/samples.json#L1), Flowchart is a single node using the legacy `graph` keyword. Ishikawa has no causes. Supply a small branching process and a problem with causes through the sample source or generator. Keep the original corpus fixtures for parser tests.

**Pass when** choosing Flowchart demonstrates a branch without `flowchart/prefer-flowchart`. Ishikawa has at least one category and no `ishikawa/no-causes`. Beta notices remain visible. Undo after a sample switch restores the previous source, as it does today.

### U7 Export the exact result on screen

**P1 · Design · [#81](https://github.com/gosuda/elegant-mermaid/issues/81)**. The [output pane](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/EnginePane.svelte#L49-L106) has an SVG URL and current revision information. Offer Save SVG, Copy text and Save JSON according to the active output. Use the current response bytes. Label the engine in comparison mode. Do not rerender with fresh defaults or infer a PNG from a screenshot.

**Pass when** the downloaded bytes match the selected response including line endings and Unicode. An edit disables export immediately, even during debounce. A failed render keeps the old preview visibly marked and unavailable for current export. Check a refused clipboard write.

### U8 Describe the diagram in the image alternative

**P1 · Design · [#79](https://github.com/gosuda/elegant-mermaid/issues/79)**. [The inline image](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/EnginePane.svelte#L91-L103) and [the enlarged image](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/DiagramDetail.svelte#L42-L57) identify the engine and revision. Expose the diagram's accessible title and description separately from engine status. Use a kind-specific fallback and a route to Text if the author supplied neither.

**Pass when** a screen reader can identify the diagram in both views and compare two results without hearing the entire source on every edit. Test an explicit title, description, no title, a stale image and repeated titles in Both mode.

### U9 Explain exactly what differs

**P2 · Design · [#82](https://github.com/gosuda/elegant-mermaid/issues/82)**. [Comparison](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/compare.ts#L40-L87) currently returns the first Layout or Text difference. Keep byte comparison authoritative. Show the changed box or route ID and the first changed field for layout JSON. Expose Text independently when both differ. Long lines need a bounded excerpt and access to the raw output.

In a [controlled comparison](checks.md#exercise-the-editor-and-worker-paths), identical code, span and message produced one “Go and Rust” warning even when Rust supplied an error without a fix. The [full comparison](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/diagnostics.ts#L141-L177) detected the disagreement. Keep that warning and expose both severities and edit owners on the affected row.

**Pass when** a one-coordinate change identifies the object, an added final newline remains visible and malformed JSON falls back to the raw line. Label SVG as unchecked unless actual SVG output was compared.

### U10 Restore the gallery position after editing

**P2 · Design · [#80](https://github.com/gosuda/elegant-mermaid/issues/80)**. The [gallery card](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/gallery/ExampleCard.svelte#L26-L65) can switch views and open a diagram. Preserve card identity and selected view when the user returns. Link to the existing [heading ID](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/gallery/ExampleCard.svelte#L20-L23) `title-{example.slug}`. Keep gallery state separate from the playground's compressed source fragment.

**Pass when** opening a comparison, following Open in playground and pressing Back restores the card, view and focus. Reloading a card link works without a previous session. An unknown ID still leaves the gallery usable.

## Sample check on December 21, 2026

In the deployed playground, select Both and SVG. Select each of the 33 options once and wait for the current Problems result. All 33 showed zero errors. Nineteen were clean. Fourteen produced 15 warnings.

| Diagnostic | Count | Samples |
| --- | ---: | --- |
| `common/no-experimental` | 13 | swimlane, agentflow, usecase, architecture, treeview, ishikawa, xychart, treemap, wardley, radar, venn, cynefin, railroad |
| `flowchart/prefer-flowchart` | 1 | flowchart |
| `ishikawa/no-causes` | 1 | ishikawa |

Ishikawa appears twice. These counts cover only the starter menu. A clean diagnostic result says nothing about endpoint ownership or marker overlap.
