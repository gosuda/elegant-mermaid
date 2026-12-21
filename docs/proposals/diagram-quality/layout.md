# Improve layout without losing meaning

[Proposal index](README.md) · [Verification](verification.md)

## Baseline

The [committed record](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/corpus/quality-exceptions.json) lists 805 exceptions across [2,075 distinct fixtures](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/corpus/quality-corpus.txt). All 805 paths are unique, belong to that set and satisfy `100 × ours > 120 × min(dagre, ELK)` for soft cost. This is 38.8%. The [advisory target](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/quality-metrics.md#L114-L127) permits 103 exceptions at this coverage. The gap is 702. A missed target does not establish a failed gate.

| Kind | Cases | Exceptions | Within-kind rate |
| --- | ---: | ---: | ---: |
| flowchart | 857 | 342 | 39.9% |
| state | 189 | 114 | 60.3% |
| er | 328 | 89 | 27.1% |
| class | 309 | 81 | 26.2% |
| swimlane | 63 | 61 | 96.8% |
| agentflow | 51 | 39 | 76.5% |
| usecase | 53 | 33 | 62.3% |
| c4 | 42 | 27 | 64.3% |
| requirement | 183 | 19 | 10.4% |

Start with the 680 exceptions that have zero crossings in all three layouts. Together they account for 12,802 of the 23,377 summed cost difference across the 805 exceptions. The parallel edge bundle has the largest difference in this subset. [Reproduce the counts and ranking](checks.md#count-layout-exceptions-and-isolate-crossing-costs).

These are calculations on stored output, without a fresh layout run. The record contains individual scores only for exceptions. It cannot establish why the other fixtures scored as they did. The [score](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/quality-metrics.md#L29-L47) is for the vector profile.

## Route experiments

Every candidate below must preserve hard geometry, authored direction, visible labels, marker ownership and deterministic output. Keep the old layout on a tie, failed validation or exhausted trial budget. Use the same integer operations in both engines and update the corresponding Lean rules. Run all nine kinds before tightening any baseline.

### L1 Reduce crossings at reciprocal hubs

**P1 · Recorded · [#84](https://github.com/gosuda/elegant-mermaid/issues/84)**. The [port matrix](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/corpus/flowchart/mermaid-rs-renderer/benches~fixtures~flowchart_port_alignment_matrix.mmd) accounts for 121 crossings and the [hub-and-spoke example](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/corpus/flowchart/mermaid-rs-renderer/docs~comparison_sources~flowchart_hub_spoke.mmd) for 24. Together they account for 145 of 629 recorded crossings, or 23.1%. The [current orientation trial](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/layout/layered.md#L265-L267) excludes unlabeled reciprocal pairs.

Test one additional port ordering for high-degree reciprocal hubs. Order the two sides together by opposite endpoint position, with original edge index as the final tie-break. Preserve each directed edge. **Pass when** both named cases are no worse and at least one has fewer crossings, with no increase in soft cost on either. Check all four directions, a one-way fan and an isolated cycle.

### L2 Separate repeated transition captions by route identity

**P1 · Recorded · [#84](https://github.com/gosuda/elegant-mermaid/issues/84)**. The [state fixture](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/corpus/state/mermaid/state-diagram-v2~nightly-check~should-render-edge-labels-correctly.mmd) has 19 crossings against dagre's 4 and ELK's 0. Several transitions share a caption. Test a destination-ordered assignment at group boundaries, keeping label identity keyed to route and declaration index.

**Pass when** crossings fall below 19 without increasing cost above 1008. Verify the repeated captions independently at their own routes, including a reversal. A non-repeated-label control must not reorder unrelated nodes.

### L3 Shorten paths through swimlane boundaries

**P1 · Recorded · [#84](https://github.com/gosuda/elegant-mermaid/issues/84)**. The [lane-header case](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/corpus/swimlane/mermaid/swimlanes~pr-check~pebr-2-edge-intrudes-lane-label.mmd) has 12 crossings at cost 399. The [messy layout](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/corpus/swimlane/mermaid/swimlanes~pr-check~14-messy-layout.mmd) has none at cost 386. Dagre scores 210 on the latter but introduces a crossing. A cost-only choice would sacrifice a clean route.

Trial the nearest free boundary slot using the full measured heading and endpoint clearances. **Pass when** the first fixture has fewer than 12 crossings at no greater cost, the second keeps zero and neither loses a heading. Include multiline headings and parallel paths. Treat existing heading clearance as a hard constraint.

### L4 Shrink return lanes with mixed label widths

**P2 · Source · [#84](https://github.com/gosuda/elegant-mermaid/issues/84)**. [The current algorithm](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/layout/layered/reversed.go#L26-L56) uses the component's widest reversed label for each lane, as [routing-26](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/layout/routing.md#L66-L74) requires. Trial a running sum of each preceding stack's own width plus two slots, in declaration order. Keep reserved lanes and loop extents separate.

**Pass when** a component with one long return label, two short ones and an unlabeled return is narrower with the same slot clearance. Test swapped order and vertical text. Uniform widths must reproduce the old formula. Amend the contract only after both profiles pass.

### L5 Explain expensive diagrams that have no crossings

**P1 · Recorded · [#75](https://github.com/gosuda/elegant-mermaid/issues/75)**. Of 805 exceptions, 745 have zero crossings. The [parallel bundle](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/corpus/flowchart/mermaid-rs-renderer/benches~fixtures~flowchart_parallel_edges_bundle.mmd) costs 284 against 121. The [parallel label stack](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/corpus/flowchart/mermaid-rs-renderer/benches~fixtures~flowchart_parallel_label_stack.mmd) costs 256 against 159, but that cheaper baseline has three crossings. [The summary](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/tools/quality/main.go#L451-L487) prints crossing counts and total costs. Extend it with per-term differences for bends, backward edges, normalized route length and normalized area.

**Pass when** the components sum to each exact integer score and identify the largest excess for both fixtures. Use that result to pick a spacing or routing change. A candidate must keep zero crossings and every separate edge. Avoid inferring the cause from totals alone.

### L6 Surface regressions hidden by aggregate improvements

**P1 · Source · [#75](https://github.com/gosuda/elegant-mermaid/issues/75)**. [The ratchet](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/tools/quality/main.go#L286-L306) checks totals and new exception paths. Two existing exceptions can exchange crossings while the total remains flat. Report per-fixture changes for every shared exception. For full coverage compare base and candidate metrics for the same fixture list and pinned reference versions.

**Pass when** a test that adds two crossings to an existing exception and removes two from another names both paths even when the aggregate gate passes. Distinguish changed inputs from layout changes. Keep the current hard gate and require a reviewer decision before accepting worse outliers.
