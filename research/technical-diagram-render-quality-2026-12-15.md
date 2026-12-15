# Diagram quality in Go and Rust

**Technical comparison, 2026-12-15.** Which defaults make a diagram easier to read, and what can both engines verify? The audience is a developer exporting diagrams for a document or terminal. The comparison covers the [same build pipeline](https://github.com/gosuda/elegant-mermaid/blob/9ba93d7e699d4d46e628e975a0252a7690f24a66/docs/examples/ci-pipeline.mmd), not every layout or a preference survey. It treats D2 and nomnoml translations as equivalent graphs, not equivalent grammars.

**Method.** Separate measured contrast, collisions and byte comparisons from aesthetic judgments. Use published specifications to establish the rules, then inspect output rather than inferring behavior from feature lists. Source labels distinguish primary material from reports and local inferences. Dates refer to access, not publication. Confidence describes the stated claim, not the renderer as a whole.

## Contrast is a floor

For ordinary labels the threshold is [4.5:1](https://www.w3.org/TR/WCAG22/#contrast-minimum). For lines necessary to understand the drawing, compare against adjacent colors at [3:1](https://www.w3.org/TR/WCAG22/#non-text-contrast). [Anti-aliasing](https://www.w3.org/WAI/WCAG22/Understanding/non-text-contrast.html) can still make a thin line hard to follow. Primary: W3C, accessed 2026-12-15, high confidence.

## Palette roles

[Radix](https://www.radix-ui.com/colors/docs/palette-composition/understanding-the-scale) describes step 3 as a component background, 10 as a hovered solid and 11 as secondary text. It does not guarantee WCAG contrast for our connector and outline combinations. Those need measurement against each rendered surface. Primary: Radix, accessed 2026-12-15, high confidence.

## Following a path

[Ware and colleagues](https://doi.org/10.1057/palgrave.ivs.9500013) studied crossings and straight continuation in a shortest-path task on spring-layout graphs. That task is a reason to inspect junctions and labels, not evidence that any particular flowchart theme wins. Primary: article abstract, accessed 2026-12-15, high confidence in the task, limited applicability to layered DAGs.

## D2 separates layout and paint

[D2 uses Dagre by default](https://d2lang.com/tour/dagre/). [ELK and TALA](https://d2lang.com/tour/layouts/) change layout, while [themes](https://d2lang.com/tour/themes/) can alter both color and label casing. Holding topology fixed and comparing defaults avoids quietly choosing a different engine for a favorable sample. Primary: D2, accessed 2026-12-15, high confidence.

## Mermaid accessible names

[Mermaid documents](https://mermaid.js.org/config/accessibility.html) how `accTitle` and `accDescr` populate SVG title and description elements and their ARIA references. [Its theming guide](https://mermaid.js.org/config/theming.html) distinguishes diagram-specific defaults. Compare a named release and kind rather than extrapolating from one screenshot. Primary: Mermaid, accessed 2026-12-15, high confidence.

## nomnoml classifiers

[nomnoml](https://nomnoml.com/) exposes direction, spacing, padding, font size, fill, stroke and edge styling. Its class boxes and flowchart shapes carry different meaning. A comparison of plain boxes should preserve edge labels and direction and disclose any syntax translation. Primary: nomnoml, accessed 2026-12-15, high confidence.

## Portability and text

[SVG 2](https://www.w3.org/TR/SVG2/text.html#Introduction) defines characters in text elements as searchable and selectable. A [glyph](https://www.w3.org/TR/SVG2/text.html#TermGlyph) is a graphic unit that need not map one-to-one to characters. Converting text to outlines can protect placement, but requires a separate accessible description. Primary: W3C, accessed 2026-12-15, high confidence.

## Where labels collide

[Hu’s ePRISM paper](https://arxiv.org/abs/0911.0626) reports an overlap-removal technique with an explicit limitation on labels between the same pair of nodes. A layout that clears the nodes does not necessarily clear the labels. Primary: paper, accessed 2026-12-15, medium confidence in transfer to orthogonal routing.

## Narrow containers

The [W3C reflow guidance](https://www.w3.org/WAI/WCAG22/Understanding/reflow) allows two-dimensional scrolling when both dimensions convey meaning. [Technique C37](https://www.w3.org/WAI/WCAG22/Techniques/css/C37) describes fitting images to the available width. Fit and legibility are separate tests: a scaled-down diagram can fit while the type becomes unreadable. Primary: W3C, accessed 2026-12-15, high confidence.

## What the issue trackers establish

[Mermaid PR 8433](https://github.com/mermaid-js/mermaid/pull/8433) discusses clipping of non-centered self-messages. Its description excludes default centering. [PR 9220](https://github.com/mermaid-js/mermaid/pull/9220) changed arrowheads and numbering, not label clearance. Neither is a drop-in fix for a lifeline through a centered message. Primary: pull requests, accessed 2026-12-15, high confidence on scope. [nomnoml issue 211](https://github.com/skanaar/nomnoml/issues/211) and [D2 issue 3072](https://github.com/d2lang/d2/issues/3072) describe overlap cases. These are user reports, not controlled comparisons. Low confidence as evidence about current releases.

## Key findings

[WCAG 2.2](https://www.w3.org/TR/WCAG22/#contrast-minimum) sets a higher minimum for ordinary text than for [meaningful graphical marks](https://www.w3.org/TR/WCAG22/#non-text-contrast). A line that meets the graphical minimum need not make a readable label. Primary, accessed 2026-12-15, high confidence.

[Radix](https://www.radix-ui.com/colors/docs/palette-composition/understanding-the-scale) distinguishes fills, borders and readable foregrounds. This supports assigning different roles to the box edge and the connecting line, rather than using one gray for both. Primary, accessed 2026-12-15; role guidance high confidence, aesthetic preference an inference.

[D2](https://d2lang.com/tour/layouts/) separates layout engines from [themes](https://d2lang.com/tour/themes/). A palette comparison cannot settle whether a different router would draw fewer crossings. Primary, accessed 2026-12-15, high confidence.

[Mermaid](https://mermaid.js.org/config/accessibility.html) exposes an accessible title and description. A visible caption alone is not evidence that the exported image carries that description. Primary, accessed 2026-12-15, high confidence.

[SVG text](https://www.w3.org/TR/SVG2/text.html#Introduction) retains textual content. An outlined label and a text node can look alike while supporting different selection and search behavior. That distinction matters in a narrow [reflowing document](https://www.w3.org/WAI/WCAG22/Understanding/reflow). Primary, accessed 2026-12-15, high confidence.

## Strategic recommendations

First, test intersections on the final measured label rectangles, not the source string. A crossing can impair path tracing even with a high-contrast stroke. Preserve each displaced percentage next to its own legend entry. This is a design inference, not a finding about other pie renderers ([path-reading study](https://arxiv.org/abs/0911.0626), primary, accessed 2026-12-15, medium confidence for this application).

Second, measure text against its actual fill and keep the outline legible on either side. This follows the [contrast requirements for text](https://www.w3.org/TR/WCAG22/#contrast-minimum) and [non-text content](https://www.w3.org/TR/WCAG22/#non-text-contrast), primary, accessed 2026-12-15, high confidence.

Third, compare the same [pipeline](https://github.com/gosuda/elegant-mermaid/blob/9ba93d7e699d4d46e628e975a0252a7690f24a66/docs/examples/ci-pipeline.mmd) at equal display widths with the original source, layout choice and text mode recorded. This recommendation follows from the [choice of layout engines in D2](https://d2lang.com/tour/layouts/), primary, accessed 2026-12-15, medium confidence.

## Risks and uncertainties

The [D2 report](https://github.com/d2lang/d2/issues/3072) and [nomnoml report](https://github.com/skanaar/nomnoml/issues/211) are individual cases, not failure rates. The [Mermaid self-message proposal](https://github.com/mermaid-js/mermaid/pull/8433) and [arrowhead change](https://github.com/mermaid-js/mermaid/pull/9220) do not establish a fix for an intervening lifeline. Primary tracker records, accessed 2026-12-15, low confidence for generalization. No preference study was conducted. A browser screenshot cannot predict font substitution on a different machine or establish an overall winner.

## Next steps

Use the [pipeline](https://github.com/gosuda/elegant-mermaid/blob/9ba93d7e699d4d46e628e975a0252a7690f24a66/docs/examples/ci-pipeline.mmd) to distinguish the two questions a release decision needs: can readers trace the failed branch correctly, and can they still read each label at the target width? Compare task accuracy before asking which design they prefer. This is a proposed decision test, not measured user behavior (primary fixture, accessed 2026-12-15).
