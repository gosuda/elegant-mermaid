# Ports and orthogonal routing

This file defines the ports, the orthogonal routing with slot assignment, the reversed-edge lanes, the self-loops, the route labels, and the corners of the layered family.

## Ports

- routing-01: Ports MUST belong to the triple (node, side, neighbour). [just lean-parity]
    A node has top ports for its distinct upper neighbours and bottom ports for its distinct lower neighbours.
- routing-02: Each chain edge MUST leave its source through a bottom port and enter its target through a top port. [just lean-parity]
- routing-03: Port `i` of `k` on a side (0-indexed in port order) MUST sit at `x = L + floor_div((i + 1) * w, k + 1)`. [just lean-parity]
    `L` is the left border and `w` the width of the node.
- routing-04: The port count `k` MUST be known after the ordering phase, so the size phase can size the node, and port positions MUST be set after the cross-axis coordinate phase. [just lean-parity]
- routing-05: Port order on a side MUST be the neighbour's `x`, then the neighbour's `decl`. [just lean-parity]
    Group proxy ports MUST use the horizontal span of the proxy's own cluster's ordering borders at the proxy's own rank and the same distinct-neighbour spacing rule. Let `lo_k` be the left edge of the left border at that rank and `hi_k` the right edge of the right border at that rank. The route-input proxy MUST have `w = hi_k - lo_k` and `x = lo_k + floor_div(w, 2)`. If that rank has no left border or no right border for the cluster, the phase MUST fail with a graph error and MUST NOT use the global frame bounds. The bounds over all ranks of the cluster MUST stay the source of the frame rectangle. The phase MUST set these boundary ports before slot assignment, and MUST NOT clip completed routes to a frame afterward. Equal proxy keys MUST sort by cluster declaration index, top before bottom, route declaration index, then source before target. A group self-loop MUST use the loop-band rule on the final frame. Proxy routing MUST NOT change authored endpoint IDs, ancestry, or clearance exemptions.
    When a top proxy's adjacent route segment enters the frame interior, the route MUST first follow the top frame boundary from its unchanged port to the leading frame boundary, then follow that boundary to the ordinary channel. A source uses `(port_x, frame_top)`, `(frame_left, frame_top)`, `(frame_left, channel_y)` before the channel continuation; a target MUST use the reverse sequence. Consecutive duplicates MUST be omitted. A top port approached from outside the frame MUST keep its ordinary stub. Title text MUST stay inside the horizontal padding, clear of this boundary gutter.
- routing-37: The target-end run of a reversed edge whose original target is a group top proxy MUST be one routing segment with `x_src = frame_left` and `x_tgt` at its lane. [just lean-parity]
    `frame_left` is the minimum, over every left-border node of the cluster at every rank of the cluster, of `x - floor_div(w, 2)`. It is the leading frame boundary of routing-05, and it is the `x` where the drawn run meets the gutter. The `key` of routing-15 MUST use this `x_src`. The run then ties on `c` and `k` with every segment that leaves the same top proxy through the `frame_left` gutter, and the lower `decl` takes the lower slot line. The phase MUST NOT use the centre of a border node, and MUST NOT use the borders of one rank only.
- routing-06: A label node MUST have one top port and one bottom port, both at its left border `x - floor_div(w, 2)`. [just lean-parity]
- routing-07: Edges that share a triple MUST share a trunk: they use one segment in the routing phase. [just lean-parity]
- routing-08: A layered kind MUST use top and bottom ports only. [just lean-parity]
    Grid kinds place side ports by the Architecture rules of spec/layout/grid.md.

## Label chains

- routing-09: The chain route of a label node MUST run along the box's left border, so it does not cross the label text. [just lean-parity]

## Orthogonal routing

- routing-10: In a layered kind, between rank `r` and rank `r + 1`, each chain edge MUST be one route: a stub from its source bottom port down to the slot line of its segment, one horizontal run on that line, and a stub from the line down to its target top port. [just lean-parity]
- routing-11: The slot line of slot index `s` in `0 .. S_r - 1` MUST be `ys(s) = rank_top[r] + H_r + slot * (s + 1) + floor_div(slot, 2)`. [just lean-parity]
    Every slot line lies above `rank_top[r + 1]`. The distance `rank_top[r + 1] - (rank_top[r] + H_r)` is `g_r + slot * S_r` with `g_r >= ceil_div(rank_gap, 2)` (layered-51), and `floor_div(slot, 2) < ceil_div(rank_gap, 2)` in both profiles.
- routing-12: The stub length MUST be the distance from the port to its slot line, and it MUST be at least `slot`. [just lean-parity]
    `ys(0) - (rank_top[r] + H_r)` is at least `slot`.
- routing-13: A segment MUST be a horizontal run from `x_src` to `x_tgt`, with the interval `[min(x_src, x_tgt), max(x_src, x_tgt)]`. [just lean-parity]
    `x_tgt` is the target port column. `x_src` is the segment's drawn source-run column: the source port column ordinarily, the `frame_left` gutter column of routing-05 for a top-proxy segment, or the jog column of routing-16 for a jogged segment. A segment with `x_src = x_tgt` is straight, takes no slot, and conflicts with nothing. When a jogged segment takes a slot, its route MUST leave the source port along the tail's outgoing edge to `x_src`, drop at `x_src` to its slot line, run horizontally to `x_tgt`, and drop at `x_tgt` to the target port.
- routing-14: Two non-straight segments in one channel MUST count as conflicting exactly when their closed intervals intersect and they do not share a trunk (same source triple and same target triple). [just lean-parity]
- routing-15: Shared-column precedence MUST hold as follows: `slotAbove(a, b)` holds exactly when `a` and `b` are both non-straight and, if both are reversed-edge runs with the same `x_tgt`, `run(a) = 1` and `run(b) = 0`, and otherwise `upColumn(a) = downColumn(b)`. [just lean-parity]
    It means `a` MUST precede `b` in the slot order of routing-16, so a conflicting pair takes `slot(a) < slot(b)`. `upColumn(s)` is `x_src` and `downColumn(s)` is `x_tgt`, except for the source-end run of a reversed edge (`run = 0`, no edges), where `upColumn(s)` is `x_tgt` (its lane) and `downColumn(s)` is `x_src`. For a chain segment, its drop at `x_src` would cross the other segment's horizontal run if it sat below that run on a shared column, so it MUST sit above it.
    Tie key `key(s) = (c, k, decl, run)`: `c` is 1 for a right-going segment (`x_tgt > x_src`) and 0 otherwise; `k` is `-x_src` when `c` is 1 and `x_src` when `c` is 0; `decl` is the lowest `decl` of the edges of `s`, or the reversed edge's `decl` for a reversed run; `run` is 0 for a chain segment and for the source-end run of a reversed edge, and 1 for the target-end run. The key applies to every segment of a channel, including both runs of a reversed edge; it MUST order slot-order construction and jog visits in routing-16 and MUST NOT override `slotAbove`.
    A straight segment has `slotAbove` in neither direction, because it conflicts with nothing (routing-13), and its key has no slot effect. The two runs of one reversed edge reaching one lane in one channel MUST order target-end (`run = 1`) above source-end (`run = 0`).
- routing-16: Before numbering a gap, the phase MUST jog segments caught in a shared-column cycle, then MUST build the slot order, then MUST number slots front to back along that order. [just lean-parity]
    A chain segment is in a column cycle when some other segment `u` in the gap has both `slotAbove(k, u)` and `slotAbove(u, k)` true: the two segments swap up and down columns, so no slot order separates their drops. When any chain segment is in a cycle, visit chain segments from the greatest `key(s)` down (greatest segment index in the gap on a key tie, keys taken before any jog in the gap); reversed runs MUST NOT be jogged. For a visited segment `k` still in a cycle on the current columns, let `own` be its `x_src` before any jog in the gap; its candidate neighbours are the nearest `x_src` values left and right of `own` among chain segments with the same tail, also taken before any jog. Try the neighbour toward `x_tgt` first (right when `x_tgt > own`, left otherwise), then the other side, with candidate `c = floor_div(own + n, 2)` for neighbour `n`; accept the first side with `c != own`, `c != n`, and `c` used by no segment of the gap as `x_src` or `x_tgt` on the current columns. On acceptance `k`'s `x_src` MUST become `c` (routing-13); if neither side accepts, `k` MUST stay unchanged. Later visits MUST use the pre-jog neighbour snapshot for `own` and neighbours, and the current columns for the cycle recheck and the free-column test.
    The slot order MUST be built from the last position backwards: repeatedly take the greatest `key(s)` (greatest segment index on a tie, keys on the post-jog columns) among unplaced segments `s` with no unplaced segment `t` such that `slotAbove(s, t)` holds, and when no such segment exists the cycle fallback MUST take the greatest `key(s)` among all unplaced segments; place each taken segment at the next position from the end. Straight segments appear in the order but take no slot. Numbering MUST walk the order from the first position: a non-straight segment MUST get slot 0 when no earlier segment conflicts with it (routing-14), and otherwise `1 + max slot(u)` over earlier conflicting segments `u`; a straight segment MUST get no slot.
- routing-17: `S_r` MUST be `max slot + 1` over the non-straight segments of the channel, or 0 when there are none. [just lean-parity]
- routing-18: Edges that share a trunk MUST use one segment, one slot, and one drawn line. [just lean-parity]
- routing-19: In the vector profile, a corner between segments of lengths `l1` and `l2` MUST have the radius `min(corner_radius, floor_div(min(l1, l2), 2))`. [just go-check]
- routing-20: In the cell profile, corners MUST be square and drawn with box-drawing glyphs. [just lean-parity]
    Every slot is one cell wide.

## Reversed-edge lanes

- routing-21: A reversed edge of a layered kind MUST be drawn from its original source `s` to its original target `t` as one route through `(px_s, s.y)`, `(px_s, cs)`, `(lane, cs)`, `(lane, ct)`, `(rt, ct)`, `(rt, t.y + t.h)`, `(px_t, t.y + t.h)`, with consecutive duplicates omitted. [just lean-parity]
    `px_s` is the top port of `s` and `px_t` the bottom port of `t` on this edge's chain. `rt` is the target-run column, the source-run column of the first chain edge: ordinarily `px_t`, but the `frame_left` gutter column of routing-05 and routing-37 when that edge leaves a top proxy at `t` through the gutter. The route therefore has six points when `rt = px_t`. The forward chain runs from `t` to `s`, so `rank[s] - rank[t] >= 1`, or `>= 2` when the edge is labelled (the rank phase). Hence `s` is never in rank 0, `t` is never in the last rank, and `s` and `t` never share a rank.
- routing-22: `cs` MUST be a slot line of gap `rank[s] - 1`, the gap below rank `rank[s] - 1` and above the rank of `s`, and `ct` MUST be a slot line of gap `rank[t]`, the gap below the rank of `t`. [just lean-parity]
    The source-end run from `px_s` to the lane is one routing segment of gap `rank[s] - 1` with `x_src = px_s`, `x_tgt = lane`, and `run = 0`. The target-end run from `rt` to the lane is one routing segment of gap `rank[t]` with `x_src = rt`, `x_tgt = lane`, and `run = 1`.
- routing-23: When `rank[s] = rank[t] + 1`, both runs MUST lie in one gap and MUST conflict there, because both reach the lane on the trailing side beyond their port columns (routing-24), so `cs` and `ct` MUST differ. Their order MUST be target-end above source-end (routing-15): `ct` MUST be the slot line of the lower slot index in that gap. [just lean-parity]
- routing-24: Lanes MUST lie on the trailing side (internal right), beyond every node. [just lean-parity]
    They do not lie beyond the top or bottom rank, because a route there would cross the interior ranks.
- routing-25: `R` MUST be `max over every node v of the component's proper graph (real, dummy, label, and border nodes) of (xr_v + E_v)`, where `E_v` is the loop extent (0 for a node without loops). [just lean-parity]
    No loop of `v` reaches past `xr_v + E_v`. Here `xr_v = x_v - floor_div(w_v, 2) + w_v` is the right border of node `v`, where `x_v` is its centre.
- routing-26: `max_lw` MUST be the widest label among the reversed edges of the component, or 0 when none is labelled, and the lane of the `i`-th reversed edge of the component in declaration order (0-based) MUST be `lane_i = R + slot + i * (2 * slot + max_lw)`. [just lean-parity]
    A label box of width `max_lw`, with one `slot` of clearance on each side, fits between lane `i` and lane `i + 1`.
- routing-27: A labelled reversed edge MUST have its label box with left edge `lane_i + slot`, width `lw_i`, and height `lh_i`, at `top0 = floor_div(cs + ct, 2) - floor_div(lh_i, 2)` when that centred top clears every crossing line, and otherwise at the nearest clear top defined below, right of its lane so the lane line does not cross the text. [just lean-parity]
    Let `clearance = floor_div(slot, 2)` and `left = lane_i + slot`. A crossing line is the slot line `y` of either end of any reversed run `j` of the component whose end port column `x` (top port of its source for the source-end, bottom port of its target for the target-end) satisfies `min(x, lane_j) < left + lw_i` and `left <= max(x, lane_j)`. A top `t` clears a line `y` when `y < t - clearance` or `t + lh_i + clearance <= y`, and clears the label when it clears every crossing line. When `top0` does not clear, the top MUST be the candidate in `{l + clearance + 1, l - lh_i - clearance : l a crossing line}` that clears every crossing line and minimises `|t - top0|`, with ties taken at the smaller `t` (upward); when no candidate clears, the top MUST remain `top0`. Since `lw_i <= max_lw` (routing-26), the box ends at or before one `slot` before lane `i + 1`, and `lw_i` and `lh_i` are the label width and height of the size phase. Its label node stays in its chain for ordering and separation, and the chain nodes of a reversed edge are not drawn.
- routing-28: A reversed run MUST share no trunk, because its far end is its own lane. [just lean-parity]
- routing-29: The routing phase MUST route no chain edge of a reversed edge, and its two runs MUST take part in the slot numbering in their place. [just lean-parity]
- routing-30: The component bounding box MUST include every lane and every reversed label box, so the last lane's label lies inside the canvas. [just lean-parity]

## Self-loops

- routing-31: For node `v` with `K` loops, loop `k` (0-based, in declaration order at `v`) MUST use `loop_band = max(2 * slot, tallest label height among the loops of v)`. [just lean-parity]
- routing-32: Loop `k` MUST have `b_k = y_v + k * loop_band`, ports `ya_k = b_k + floor_div(loop_band, 2) - slot` and `yb_k = b_k + floor_div(loop_band, 2) + slot`, and the four points `(xr_v, ya_k)`, `(xr_v + slot * (k + 1), ya_k)`, `(xr_v + slot * (k + 1), yb_k)`, and `(xr_v, yb_k)`. [just lean-parity]
- routing-33: If the loop has a label, its left border MUST be at `xr_v + slot * (K + 1)` and its vertical centre MUST be at `b_k + floor_div(loop_band, 2)`. All loop labels of one node or frame MUST use this common column beyond its outermost loop lane. [just lean-parity]
- routing-34: The loop extent MUST be `E_v = sum over k of (slot * (k + 2) + lw_k)`, where `lw_k` is the label width of loop `k` (0 without a label). [just lean-parity]
    The size phase uses `E_v` in `wsep` (spec/layout/layered.md).
- routing-35: A node with `K` self-loops MUST satisfy `h = max(h, 2 * K * loop_band)`. [just lean-parity]
    The height rule keeps every loop band above `yc_v = y_v + floor_div(h_v, 2)`, the vertical centre of `v`.

## Tie-breaks

- routing-36: The routing phases MUST break ties by this table. [just lean-parity]
    |Phase|Deterministic rule|
    |---|---|
    |Port order|neighbour `x`, then neighbour declaration index|
    |Slot assignment|build slot order from the last position backwards by shared-column precedence (routing-15); among ready segments take the greatest `(c, k, decl, run)`, tie greatest segment index; when none is ready, the cycle fallback takes the greatest key among all unplaced segments; then number front to back with `1 + max slot` over earlier conflicting segments (routing-16)|
    |Slot arc|`slotAbove(a, b)` holds only for non-straight segments, target-end above source-end for two reversed runs reaching the same lane and `upColumn(a) = downColumn(b)` otherwise (`upColumn`/`downColumn` as in routing-15); `a` precedes `b` in the slot order|
    |Cycle jog|chain segments in a column cycle, greatest key first; midpoint toward the head first, first free column wins (routing-16)|
    |Reversed label|centred top if it clears, otherwise nearest clear candidate top, tie upward at the smaller top (routing-27)|
    |Reversed lanes|lane index follows declaration order of the reversed edges|
    |Self-loops|loop index follows declaration order at the node|
