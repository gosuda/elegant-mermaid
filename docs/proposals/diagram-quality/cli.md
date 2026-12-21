# Stabilize file handling and the terminal viewer

[Proposal index](README.md) · [Diagram meaning](meaning.md)

These findings come from the pinned source and contracts. The commands and replay sequences are proposed tests for both native binaries. Use fresh temporary trees with known file contents, then compare stdout, stderr, exit status and files after each invocation.

## Input and output

### C1 Reject repeated stdin before applying any fix

**P1 · Source · [#74](https://github.com/gosuda/elegant-mermaid/issues/74)**. Both [Go](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/cli/check.go#L220-L237) and [Rust](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/crates/elegant-mermaid-cli/src/check.rs#L137-L155) collect each `-`. [Go](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/cli/lint.go#L235-L276) and [Rust](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/crates/elegant-mermaid-cli/src/lint/mod.rs#L45-L79) assign the fixed stdin response on each pass. A second EOF read can overwrite the first response. Validate operands before processing any file.

**Pass when** feeding a fixable legacy flowchart to `emd lint --fix - -` exits 2, explains the repeated operand and writes no source to stdout. Include a writable file in the same invocation and assert its bytes are unchanged. A single `-` still returns the corrected source and sends diagnostics to stderr.

### C2 Process a file once across overlapping roots

**P2 · Source · [#74](https://github.com/gosuda/elegant-mermaid/issues/74)**. [Go collection](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/cli/check.go#L220-L237) and [Rust collection](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/crates/elegant-mermaid-cli/src/check.rs#L137-L155) sort accumulated paths without removing repeats. Deduplicate identical collected paths after sorting. Keep explicit empty-root errors and the existing symlink policy. Do not collapse distinct paths by inode.

**Pass when** `emd lint --output-format json docs docs/a.mmd` reports that file once in either operand order. Include repeated roots, a nested directory, two distinct files with equal contents and an explicit empty directory. Repeat with check and fix.

### C3 Align bare extension filenames

**P2 · Source · [#74](https://github.com/gosuda/elegant-mermaid/issues/74)**. [Go](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/cli/check.go#L194-L215) uses `filepath.Ext`. [Rust](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/crates/elegant-mermaid-cli/src/check.rs#L157-L172) uses `Path::extension` for diagram files. They disagree on filenames consisting solely of `.mmd` or `.mermaid`. Accept both names consistently with the existing Markdown suffix rule.

**Pass when** explicit and directory scans produce identical check and lint results for both names, normal names and a bare `.md`. Preserve exclusions for hidden subdirectories, symlinks and unsupported suffixes.

### C4 Keep text files reproducible across terminals

**P2 · Policy change · [#83](https://github.com/gosuda/elegant-mermaid/issues/83)**. [Color policy](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/cli.md#L142-L148) follows the terminal status of stdout. [Encoding](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/cli/commands.go#L290-L318) can therefore color bytes destined for a file. Make the final destination decisive for automatic color when no explicit override applies. Keep terminal stdout colored when appropriate.

**Pass when** `emd render -e text -o demo.txt demo.mmd` gives identical plain bytes under a pseudo-terminal and a pipe with color variables unset. Test `--color always`, `--color never` and documented environment precedence separately. Keep machine formats color-free.

### C5 Let Go callers obtain layout diagnostics

**P2 · API proposal · [#82](https://github.com/gosuda/elegant-mermaid/issues/82)**. [Go Layout](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/render.go#L52-L60) discards diagnostics that [Rust](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/crates/elegant-mermaid/src/public_render.rs#L100-L120) collects. Offer `LayoutWithDiagnostics` through the same implementation, preserving the old signature and cancellation behavior.

**Pass when** the [missing icon example](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/layout/icons_test.go#L13) returns exactly one `icon/pack-missing` information diagnostic at the node span, in line with the [icon rule](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/library-surface.md#L180). A valid pack removes it. Existing callers receive the same scene and error behavior.

## Markdown viewer

### C6 Report diagnostics at Markdown host positions

**P1 · Source · [#85](https://github.com/gosuda/elegant-mermaid/issues/85)**. [Go](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/tui/render.go#L81-L91) maps diagram offsets through the containing block. [Rust](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/crates/elegant-mermaid-cli/src/view.rs#L168-L177) parses extracted bytes and passes the document and block numbers to [diagnosis](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/crates/elegant-mermaid-cli/src/view.rs#L207-L241). Retain the block mapping until display. Reuse the coordinate conversion from [check](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/crates/elegant-mermaid-cli/src/check.rs#L51-L67).

**Pass when** a Markdown file with CRLF prose, a valid first fence and a malformed second fence in a blockquote gives the same line and column in both viewers and `emd check`. Replay `settle`, `key n`, `settle`. Include a multibyte prefix.

### C7 Handle the last fence disappearing

**P1 · Source · [#85](https://github.com/gosuda/elegant-mermaid/issues/85)**. [Go](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/tui/render.go#L70-L79) has a missing-block state with zero errors. [Rust](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/crates/elegant-mermaid-cli/src/view.rs#L151-L167) creates one error. Treat an empty Markdown host as its own viewer state. Clear obsolete output, block counters and automatically opened diagnostics. Keep the standalone CLI exit contract separate.

**Pass when** opening a file without fences and deleting its final fence after a successful render show the same [viewer message](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/viewer.md#L20) with no stale image. Add a fence back and confirm that rendering resumes without a restart.

### C8 Honor navigation before the first result

**P1 · Source · [#85](https://github.com/gosuda/elegant-mermaid/issues/85)**. [Go replay](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/tui/replay.go#L27-L35) sets block metadata at source installation. [Rust](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/crates/elegant-mermaid-cli/src/view.rs#L94-L97) ignores navigation without a block. Refresh the block index when installing a source, including [replay replacements](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/crates/elegant-mermaid-cli/src/view.rs#L479-L498). Do not wait for the rendering worker.

**Pass when** `key n` then `settle` on two fences shows 2/2. Repeat after replacing one fence with two before settling. Test previous-from-first, a smaller replacement and a plain diagram. Old worker replies cannot reset current selection.

## Recovery

### C9 Detect a worker that exits without a reply

**P1 · Failure-mode test · [#85](https://github.com/gosuda/elegant-mermaid/issues/85)**. [The Rust live session](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/crates/elegant-mermaid-cli/src/view.rs#L596-L609) retains its own completion sender. [Polling](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/crates/elegant-mermaid-cli/src/view.rs#L645-L668) joins the worker only after a received value. A worker that ends without sending could leave rendering suspended. This is an injected failure case. No diagram is known to trigger it.

Give each worker sole ownership of its completion sender or return its result through the join handle. **Pass when** an injected early exit yields `WorkerFailed` within a bounded wait and restores the cursor and terminal mode. Test success, cancellation and rapid edits separately. A normal shutdown must not appear as a crash.

### C10 Make the last diagnostic reachable at minimum size

**P2 · Design · [#85](https://github.com/gosuda/elegant-mermaid/issues/85)**. With one content slot, [viewer-45](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/viewer.md#L125-L126) can devote that slot to the overflow count. Add diagnostic selection and panel-local scrolling. Keep diagram pan independent. Give a selected long message a readable detail view.

**Pass when** a 20 × 5 replay can reach the first and last error, read the full message, resize to a larger terminal and return to the same diagram position. Clamp selection when diagnostics change. Update the Go and Rust frame expectations together.
