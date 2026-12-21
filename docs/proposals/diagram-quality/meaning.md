# Preserve diagram meaning

[Proposal index](README.md) · [Layout work](layout.md)

A matching pair of engines can still tell the wrong story. For each change, write an expected result from the source or an independent reference first. Then compare both engines with it. Keep existing diagrams without the changed feature as controls.

## Relationships and shapes

### D1 Keep the ER markers on the correct entities

**P0 · Reproduced · [#64](https://github.com/gosuda/elegant-mermaid/issues/64)**. [Open the example](https://gosuda.github.io/elegant-mermaid/#s=JctBCsIwEAXQqwx_nV4gW9ulFKruBBnTIQmmSUkTFNLeXcT9ew1bNtCQ3Hu2mZd7JDrdLtfxPEy0712XGo1TP0ykaQ1sZINCWgt0Q3GyyC8HsRxLF7x1BQpPNi-bU40zdKwhKBjHeZMCjRq9SbNAYeHP4-3n4v7oOL4) and select Text. In `CUSTOMER ||--o{ ORDER : places`, both engines put `*` beside CUSTOMER and `1` beside ORDER. [Rule er-32](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/grammar/er.md#L195-L196) and the [stored upstream SVG](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/docs/examples/versus/store-schema.mermaid.svg#L99) specify the opposite.

[Go](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/model/er/model.go#L206-L222) and [Rust](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/crates/elegant-mermaid/src/model/er.rs#L241-L255) copy the right marker and span to the start. Bind the left pair to the start and the right pair to the end. [Layout](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/layout/er.go#L129-L136) can continue forwarding those values. Replace the [reversed expectations](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/layout/er_test.go#L59-L65) and check the [unmarked parent](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/layout/er_test.go#L117-L127) on both sides.

**Pass when** CUSTOMER is exactly one and ORDER is zero or more in SVG, PNG and text. Check every unequal pair with identifying and dashed lines. Swap declarations and vary orientation. Preserve spans, loops and parallel relations by authored endpoint. Refresh project examples only after the independent check passes.

### D2 Draw class counts near each endpoint

**P1 · Reproduced · [#65](https://github.com/gosuda/elegant-mermaid/issues/65)**. [Open the example](https://gosuda.github.io/elegant-mermaid/#s=Jco9CgIxEAbQqwxfKVnRNoUg2HiHgIyzIQlmJ5IfV1j27ha--m1oVWAhmVu7JQ6VF6dEV5EytJPD2YGm6UIOp-Px4EB3_ZQkniyVVRsMyrvDbujRLx4WPvvA2qecQuwweLK8Qi1DZ1gdORtI5Np8h8XQJGX2MFj4-1jT3OM_7fsP). Both engines draw “owns” and omit `1` and `0..*` from SVG and Text. The [billing model](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/docs/examples/billing-model.mmd#L17-L18) contains two more examples. [The model contract](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/grammar/class.md#L256) retains multiplicities. [Go](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/layout/class.go#L55-L63) and [Rust](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/crates/elegant-mermaid/src/layout/class.rs#L119-L130) create a label for the relation name alone.

Reserve measured boxes keyed by relation ID and authored side. A center-label stack cannot express proximity to two different endpoints. **Pass when** `1` stays beside Account and `0..*` beside Invoice, clear of arrowheads and the name. Include one-sided counts, a loop, two parallel links and reversed rank order. The zero-count-label control keeps its existing geometry.

### D3 Give same-date Gantt events separate rows

**P1 · Reproduced · [#66](https://github.com/gosuda/elegant-mermaid/issues/66)**. [Open the example](https://gosuda.github.io/elegant-mermaid/#s=Xc7BasMwEATQX1n2LIFlctI59FRDyc0QCBtpsURlychrOxDy70UEWuhtmHmHeeJaHVqcKItcM4An4Y9SZxIYx3HUw6DP5zas7CSWDBdOTCu36qvyQpXBLgr6zpx0Z3RnWvZtvvAe-QC7cxUFu_lDxih4m0_asgu_pv9vUGFZBO0TJfDMaJETt7M6xSkIKryT-55q2bJHm7eUFLpAdWVBi1uOrnhGhTM9bkf0Et7o9foB) and enlarge Go to 100%. Review and Launch overlap on January 11. Text keeps Review. The [fixed marker baseline](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/layout/chart/gantt_place.go#L159-L165) explains the overlap. [Rule charts-185](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/layout/charts.md#L97-L101) currently permits dropping a colliding cell label.

Pack authored event names in source order after clamping to the visible width. Use the first row with enough clearance and grow the canvas. Keep optional tick suppression separate. **Pass when** both names appear once and point to the same date. Test adjacent long names at both ends. Keep isolated markers and task bars stationary.

### D4 Draw the shape the author selected

**P1 · Reproduced · [#67](https://github.com/gosuda/elegant-mermaid/issues/67)**. [Open the example](https://gosuda.github.io/elegant-mermaid/#s=Jc3NCgIhGEbhW5F3peDcgIuiv12rBtpUhKmNkqPhfDLBMPceTcsHDpwJQzFQeMY8Gq8LsePpmhjb8JZ0IcGaZsW201nHYNfzot2Ft5SLE7eFe84PyQoBifwmqAnkXe-g4KLrdKImhs4TJB7avLqSa7JQqcYo8TsOjqBQUzDZOkj0-nMfgyX_j-b5Cw). Both SVG previews show four rectangles for `A(Start) --> B{Valid?} --> C[(Store)] --> D((End))`. The fresh editor also starts with `B{Choice}`. The [shape table](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/grammar/flowchart.md#L399-L410) distinguishes these nodes and [layout input](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/layout/flowchart.go#L17-L24) already carries shape IDs.

Begin with those four outlines. Measure the interior needed for labels, then project ports onto the painted outlines using the [state and use-case rules](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/scene.md#L53-L54) where applicable. **Pass when** shorthand and explicit aliases yield equivalent outlines, the decision has four sides with sloped edges, and arrows touch the perimeter in LR and TB. Include long text and an incoming return edge. Document cell approximations separately.

## Terminal output without color

These are proposed changes to the output contract. Compare ASCII and Unicode with color disabled. Assert the actual text and ownership of each label before updating goldens.

### D5 Pair every pie category with its share

**P1 · Design · [#83](https://github.com/gosuda/elegant-mermaid/issues/83)**. The [legend builder](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/layout/chart/pie.go#L136-L146) adds a percentage for moved labels. In [monochrome output](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/docs/examples/usage-share.txt#L1-L18), a reader must otherwise match separate slices to their names. Make the cell legend authoritative, with one percentage per category and optional raw values under `showData`. **Pass when** equal shares retain declaration order and a [duplicate label](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/grammar/pie.md#L90) keeps only its first value. Show `<1%` for a positive share that would round to zero. An [all-zero chart](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/layout/charts.md#L280-L289) draws no slices or percentages. Preserve vector placement.

### D6 Retain combined Gantt statuses

**P2 · Design · [#83](https://github.com/gosuda/elegant-mermaid/issues/83)**. A single [bar style](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/layout/charts.md#L99-L101) chooses one state by precedence. In the [release plan](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/docs/examples/release-plan.txt#L8-L21), monochrome readers need the task state as text. Measure a compact suffix for all authored status flags in a stable order. **Pass when** `crit, done` displays both states, a plain task gains no suffix, and dates and durations remain unchanged. Check tight rows with D3.

### D7 Show journey scores as digits

**P2 · Design · [#83](https://github.com/gosuda/elegant-mermaid/issues/83)**. The [cell painter](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/internal/layout/lanes/journey_paint.go#L68-L71) chooses the same ring at every score. Put the score in its existing cell. **Pass when** a five-step journey with scores 1 through 5 reads back in the right order even without the vertical axis. Verify the chart width, actor labels and vector faces are unchanged.
