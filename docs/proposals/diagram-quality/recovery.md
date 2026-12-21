# Keep edits, previews and worker replies in sync

[Proposal index](README.md) · [Playground design](playground.md)

Use one rule for actions that depend on a render. A result belongs to a document revision, the effective options, an engine instance and an operation. Display an old result only with an explicit state. Never let it change the current document.

The [page](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/routes/+page.svelte#L192-L287) currently starts work and accepts replies. The [client](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/engine-client.ts#L80-L152) owns workers and pending calls. Keep those responsibilities separate. Use the existing revision guard for rendering, and track edits immediately because the guard advances after debounce.

## Protect the document

### R1 Report only fixes that reached the editor

**P1 · Source · [#72](https://github.com/gosuda/elegant-mermaid/issues/72)**. [Fix all](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/routes/+page.svelte#L447-L469) compares current text with the captured input before replacing it, then reports the engine's applied count even if it skipped the replacement. Bind the response to the edit generation and captured engine. Discard it on a newer edit, including an edit followed by undo. Report a stale result without claiming success.

**Pass when** a delayed fix for A cannot change B or report an applied fix on B. Repeating without the intervening edit applies the change in one undo step. An engine switch never mislabels the responding engine.

### R2 Reject incomplete fix responses before replacing text

**P1 · Source · [#72](https://github.com/gosuda/elegant-mermaid/issues/72)**. [The response parser](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/response.ts#L10-L25) defaults a missing count to zero and accepts a negative integer. [The fix handler](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/routes/+page.svelte#L450-L464) does not require `ok`. Enforce the [fix response contract](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/wasm-interface.md#L55-L60) before touching the editor. Require success, a nonnegative count and unchanged text on a no-op.

**Pass when** false success flags, a missing or negative count and changed output with zero edits all preserve source and undo history. Keep a valid safe fix that leaves unrelated diagnostics. The test uses a fake worker.

### R3 Keep malformed diagnostics distinct from zero diagnostics

**P1 · Probe · [#72](https://github.com/gosuda/elegant-mermaid/issues/72)**. With `ok=true` and a diagnostics array containing only an incomplete warning, [parseResponse](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/response.ts#L10-L25) returned an empty list. [Lint acceptance](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/routes/+page.svelte#L218-L230) treats a parsed result as usable. Reject a malformed member as a failed check with the engine name. Preserve valid results from the other engine.

**Pass when** one invalid diagnostic in a mixed array cannot produce “No problems found”. Test a real empty array, a valid error with `ok=false` and the existing [unreadable response case](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/tests/ide.spec.ts#L56-L67).

### R4 Validate edit spans before mapping them into the editor

**P1 · Source · [#72](https://github.com/gosuda/elegant-mermaid/issues/72)**. [Span checks](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/diagnostics.ts#L74-L99) require integer endpoints. [Byte mapping](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/diagnostics.ts#L218-L235) clamps offsets and maps continuation bytes to the enclosing character. This can be useful for display. Edits need exact boundaries. Check order, bounds, UTF-8 boundaries and overlapping replacements before dispatching any change.

**Pass when** a synthetic edit inside an emoji, a reversed interval or overlapping replacements disable the entire affected fix. A valid adjacent pair and an insertion at EOF work. Cover CRLF, combining characters and a multibyte label. Preserve the [existing stale-text guard](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/Editor.svelte#L224-L228).

## Keep the preview honest

### R5 Mark the old preview as soon as input changes

**P1 · Probe · [#73](https://github.com/gosuda/elegant-mermaid/issues/73)**. With a valid revision 1 slot, revision 2 pending and no answer yet, [paneContent](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/view.ts#L47-L51) returned the old slot with `stale=false`. [Enlarge](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/EnginePane.svelte#L26-L35) already refuses that slot. Label the image “Updating” on an edit, switch to “Last valid result” on failure, and clear the label only after a matching reply. Retire the old comparison message at the same time.

**Pass when** a delayed worker and a fake debounce clock expose no instant in which an older diagram or match report looks current. Check source changes, theme changes and a subsequent successful retry.

### R6 Distinguish engine trouble from source errors

**P1 · Source · [#73](https://github.com/gosuda/elegant-mermaid/issues/73)**. [Dispatch](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/routes/+page.svelte#L231-L257) converts some rejected calls to empty replies. [Acceptance](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/routes/+page.svelte#L203-L216) substitutes an unsuccessful answer. [Comparison](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/compare.ts#L58-L79) can then blame the source. Carry an operation failure separately from a parse failure. Keep the last valid result labeled, with a retry for the affected engine.

**Pass when** an unreadable layout reply for valid source never asks the author to correct the diagram. A real syntax error still selects its source span. Failure on one engine leaves the other usable.

### R7 Bound work queued by rapid editing

**P2 · Probe · [#73](https://github.com/gosuda/elegant-mermaid/issues/73)**. A ready worker that never answered received all 20 direct layout requests in a client test. [The client](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/engine-client.ts#L80-L94) posts each request and [the page](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/routes/+page.svelte#L231-L264) starts four answer operations plus lint per submitted revision. The 20-call probe bypasses the page debounce. It measures queue behavior only.

Allow one active render batch and one replaceable next revision per engine. Keep explicit edit operations separate. **Pass when** holding the first batch while entering 20 more revisions runs only the first and latest render batches. Release all superseded promises. Switching to a healthy engine must remain immediate.

### R8 Recover a worker that stops after loading

**P1 · Probe · [#73](https://github.com/gosuda/elegant-mermaid/issues/73)**. [The timer](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/lib/engine-client.ts#L103-L137) covers initialization and clears on ready. A silent ready worker with a 1 ms test load timeout still had a pending call after 25 ms. Disposing it rejected all 20 test calls. This is a simulated missing reply.

Start a separate deadline when work actually begins. Let the user stop long work. Reuse the existing failure and retry paths. **Pass when** a fake clock can expire a running operation, settle all affected calls exactly once and restart the latest revision. A late result from the retired worker has no effect. Healthy long jobs within the agreed budget succeed.

## Reuse and sharing

### R9 Expire fallback links and late copy confirmations

**P1 · Source · [#81](https://github.com/gosuda/elegant-mermaid/issues/81)**. [Copy link](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/routes/+page.svelte#L496-L519) stores a manual URL after clipboard refusal. [Edits](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/routes/+page.svelte#L317-L342) do not invalidate that URL. Tie the manual field and confirmation to the exact source and effective options. Serialize clipboard writes and recheck before starting a write. If input changes during a write, identify the copied revision or clear the confirmation.

**Pass when** denial on A followed by an edit to B removes A's manual field. Delay compression, change theme and request B. The older task cannot overwrite B. Keep the field selectable on a current refusal and preserve the existing size limit.

### R10 Let explanations recover after a transient error

**P2 · Source · [#73](https://github.com/gosuda/elegant-mermaid/issues/73)**. [Explanation lookup](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/playground/src/routes/+page.svelte#L472-L494) caches a promise by code, including its error text. Cache successful explanations by code and engine version. Share an in-flight request, then evict it on a failed or unreadable result.

**Pass when** simultaneous hovers cause one call, an initial failure followed by retry returns real help and switching engine versions cannot reuse obsolete text. Keep successful repeated lookups local.

## How to repeat the module probes

The [runnable probe](checks.md#exercise-the-editor-and-worker-paths) includes the page handlers for fix, share and explanation requests. Run it on the revision linked in the index. In the existing playground test harness, import the response parser, pane selector and engine client. Supply a worker with a post log and no automatic answers. Start the client and send its ready event before the load timer fires. Run R3, R5, R7 and R8 independently. The observations above came from Node 24 with the repository modules and local import extensions adjusted for native TypeScript loading. All proposed changes still need browser tests.
