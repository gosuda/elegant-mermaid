# Diagram correctness, playground and theme proposals

Make diagrams trustworthy at a glance and give authors enough space to read the result while they edit. Start with [#64](https://github.com/gosuda/elegant-mermaid/issues/64). Both engines agree that the example has one order per customer, while the source permits many orders per customer.

This is a proposal against [6ca1236](https://github.com/gosuda/elegant-mermaid/commit/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3) on December 21, 2026. No runtime behavior, defaults, reference output or CI settings change here.

[Run the four checks](checks.md) to reproduce the geometry, editor, color and layout findings. The commands use Bash and Node.js. They work without rebuilding the engines.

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

Each detail page includes evidence, a proposed change and a result that can be checked. The six issues above are part of the 60 proposals.

| Area | IDs | Count | Start with |
| --- | --- | ---: | --- |
| [Diagram meaning](meaning.md) | D1–D7 | 7 | Verify the authored endpoints independently of engine parity. |
| [Playground](playground.md) | U1–U10 | 10 | Use the full preview width and preserve one-action comparison. |
| [Recovery](recovery.md) | R1–R10 | 10 | Protect the editor from late fix replies and partial responses. |
| [Color and defaults](themes.md) | T1–T9 | 9 | Fix contrast on Git branch cards while the trial runs. |
| [Layout](layout.md) | L1–L6 | 6 | Measure cost components and try one bounded port order. |
| [CLI, viewer and library](cli.md) | C1–C10 | 10 | Reject repeated stdin before applying fixes. |
| [Verification and releases](verification.md) | V1–V8 | 8 | Check process status as well as the geometry verdict. |

P0 identifies the reproduced reversal of meaning. P1 covers the next correctness and usability work. P2 covers follow-up refinements and behavior changes that need a contract decision. Priority describes impact. The evidence label describes confidence.

## Implementation order

1. **Protect correctness.** Start D1 and V1 independently. Use the [stored ER example](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/docs/examples/store-schema.txt#L1-L17) and independent upstream comparison before regenerating project output. Take C1 and R1–R4 in parallel with the diagram fixes.
2. **Restore the missing visual information.** Implement D2, D3 and D4 as separate changes. Add a negative control for each. Keep current results readable during edits with R5 and R6 before adding U7 export.
3. **Make the first view readable.** Land U1 with updated asset tests and failure recovery. Follow with U2–U6. Test T1 independently from layout changes. T2 and T3 must settle compatibility before any default switch.
4. **Improve routing with evidence.** Establish L5 and L6 before comparing L1–L4. Most current exceptions have zero crossings. Track readability and cost together. Add V2, V3 and V5 as independent checks.

Keep Go and Rust output changes in the same commit. Update the affected specification and Lean reference when required. Follow the [repository gates](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/AGENTS.md#L5-L35). Preserve the independent upstream comparisons. A proposal that fails its acceptance test stays open.

## What the evidence covers

- **Reproduced or measured** means a direct observation in the deployed Chrome playground. The [sample check](playground.md#sample-check-on-december-21-2026) covers all 33 choices. Width measurements cover one desktop viewport.
- **Probe** means a focused test of selected TypeScript modules or shell semantics with controlled inputs. The worker failures were simulated.
- **Recorded or computed** means a calculation from the committed fixture record or palettes. No fresh full-corpus timing or quality run is implied.
- **Source** follows a control path in the pinned revision. **Design** and **policy change** are proposals for behavior. Acceptance tests remain work for the implementation PRs.

The playground links carry the example source and options. They use the current deployed engines, so results can change after a release. Source and fixture links stay pinned to the reviewed revision.
