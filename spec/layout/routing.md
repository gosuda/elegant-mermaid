# Ports and orthogonal routing

This file defines the ports, the orthogonal routing with slot assignment, the reversed-edge lanes, the self-loops, the route labels, and the corners of the layered family.

## Ports

- routing-01: Ports MUST belong to the triple (node, side, neighbour). [just lean-parity]
    A node has top ports for its distinct upper neighbours and bottom ports for its distinct lower neighbours.
- routing-02: Except at the group proxies of routing-05, each chain edge MUST leave its source through a bottom port and enter its target through a top port. [just lean-parity]
- routing-03: A state choice diamond, a start or end circle, and a vector use-case ellipse (including a business use case) MUST centre each port at `L + floor_div(w, 2)` on each side with one distinct neighbour. On any other real, positive-height node, a side with one distinct neighbour MUST align its port with that neighbour's label gutter when the gutter is inside the usable span. The default column for port `i` of `k` on a side (0-indexed) is `L + floor_div((i + 1) * w, k + 1)`. A port MUST use this column unless a rule here or routing-06 specifies a different one. [just lean-parity]
    `L` is the left border and `w` is the node width. Only a label node offers a gutter, at its left border. Even when the gutter lies inside the usable span, the centred port stays at the tip of the diamond or on the centreline of the circle or ellipse. The usable span is `[L + inset, L + w - inset]`, where `inset = max(1, floor_div(w, 8))`. This leaves room at both corners. Parallel edges to one neighbour use one port. Group proxies keep the spacing of routing-05.
    For a vector side with at least two distinct neighbours, a real node of positive height other than a centred symbol or group proxy MUST try the facing column of each neighbour in routing-05 order. A forward label offers its gutter. A reversed label makes no offer because its text is on an exterior lane. A non-border neighbour other than a centred symbol offers its centre if the facing side has one distinct neighbour. Other neighbours make no offer.
    Use the offer only if it lies in the usable span, follows the preceding chosen port by at least `port_gap` when one exists, and leaves at least `port_gap` before the next default column when one exists. Otherwise keep the default. A set of parallel edges counts once. The cell profile keeps the default spacing on these sides.
    When the two neighbours on a side are label nodes, check the two far endpoints before accepting either offer. Treat them as peers if they are distinct boxes of equal width and height on the same rank, and their centres straddle the centre of the shared node symmetrically. Allow one coordinate unit of rounding in the sum of the two offsets. For peers, accept both offers together only if each passes the tests above, using the first offer when testing the second. Otherwise keep both default ports. Do not move the shared node to reach an outside column.
- routing-04: The port count `k` MUST be known after the ordering phase, so the size phase can size the node, and port positions MUST be set after the cross-axis coordinate phase. [just lean-parity]
- routing-05: Port order on a side MUST be the neighbour's `x`, then the neighbour's `decl`, then its proper-node index. [just lean-parity]
    Group proxy ports MUST use the horizontal span of the proxy's own cluster's ordering borders at the proxy's own rank and the same distinct-neighbour spacing rule. Let `lo_k` be the left edge of the left border at that rank and `hi_k` the right edge of the right border at that rank. The route-input proxy MUST have `w = hi_k - lo_k` and `x = lo_k + floor_div(w, 2)`. If that rank has no left border or no right border for the cluster, the phase MUST fail with a graph error and MUST NOT use the global frame bounds. The bounds over all ranks of the cluster MUST stay the source of the frame rectangle. The phase MUST set these boundary ports before slot assignment, and MUST NOT clip completed routes to a frame afterward. Equal proxy keys MUST sort by cluster declaration index, top before bottom, route declaration index, then source before target. A group self-loop MUST use the loop-band rule on the final frame. Proxy routing MUST NOT change authored endpoint IDs, ancestry, or clearance exemptions.
    When a top proxy's adjacent route segment enters the frame interior, the route MUST first follow the top frame boundary from its unchanged port to the leading frame boundary, then follow that boundary to the ordinary channel. A source uses `(port_x, frame_top)`, `(frame_left, frame_top)`, `(frame_left, channel_y)` before the channel continuation; a target MUST use the reverse sequence. Consecutive duplicates MUST be omitted. A top port approached from outside the frame MUST keep its ordinary stub. Title text MUST stay inside the horizontal padding, clear of this boundary gutter.
- routing-37: The target-end run of a reversed edge whose original target is a group top proxy MUST be one routing segment with `x_src = frame_left` and `x_tgt` at its lane. [just lean-parity]
    `frame_left` is the minimum, over every left-border node of the cluster at every rank of the cluster, of `x - floor_div(w, 2)`. It is the leading frame boundary of routing-05, and it is the `x` where the drawn run meets the gutter. The `key` of routing-15 MUST use this `x_src`. The run then ties on `c` and `k` with every segment that leaves the same top proxy through the `frame_left` gutter, and the lower `decl` takes the lower slot line. The phase MUST NOT use the centre of a border node, and MUST NOT use the borders of one rank only.
- routing-06: A label node MUST have one top port and one bottom port, both at its left border `x - floor_div(w, 2)`. [just lean-parity]
- routing-07: Forward chain edges that share both endpoint triples MUST share a trunk: they use one segment in the routing phase. [just lean-parity]
- routing-08: A chain MUST use top and bottom ports. Self-loops use the side ports in routing-32. [just lean-parity]
    Grid kinds place side ports by the Architecture rules of spec/layout/grid.md.

## Label chains

- routing-09: A forward label's route MUST follow the leading boundary of its reservation. The text MUST start one gutter beyond that line, as defined in layered-11: to the right for TB and BT, and below for LR and RL. [just lean-parity]

## Orthogonal routing

- routing-10: Except at the group proxies of routing-05, a chain edge between consecutive ranks MUST leave the source bottom port, reach the source-run column of routing-13, and descend to the target top port. If the columns differ, the route MUST turn at its slot line and run horizontally to the target column. [just lean-parity]
- routing-11: The slot line of slot index `s` in `0 .. S_r - 1` MUST be `ys(s) = rank_top[r] + H_r + slot * (s + 1) + floor_div(slot, 2)`. [just lean-parity]
    Every slot line lies above `rank_top[r + 1]`. The distance `rank_top[r + 1] - (rank_top[r] + H_r)` is `g_r + slot * S_r` with `g_r >= ceil_div(rank_gap, 2)` (layered-51), and `floor_div(slot, 2) < ceil_div(rank_gap, 2)` in both profiles.
- routing-12: The stub length MUST be the distance from the port to its slot line, and it MUST be at least `slot`. [just lean-parity]
    `ys(0) - (rank_top[r] + H_r)` is at least `slot`.
- routing-13: A segment MUST be a horizontal run from `x_src` to `x_tgt`, with the interval `[min(x_src, x_tgt), max(x_src, x_tgt)]`. [just lean-parity]
    `x_tgt` is the target port column. `x_src` is the segment's drawn source-run column: the source port column ordinarily, the `frame_left` gutter column of routing-05 for a top-proxy segment, or the jog column of routing-16 for a jogged segment. A segment with `x_src = x_tgt` is straight, takes no slot, and conflicts with nothing. When a jogged segment takes a slot, its route MUST leave the source port along the tail's outgoing edge to `x_src`, drop at `x_src` to its slot line, run horizontally to `x_tgt`, and drop at `x_tgt` to the target port.
- routing-14: Two non-straight segments in one channel MUST count as conflicting exactly when their closed intervals intersect and they do not share a trunk (same source triple and same target triple). [just lean-parity]
- routing-15: The router MUST give shared columns priority over the direction key. A straight segment has no precedence constraint. [just lean-parity]
    For a non-straight segment, the upper column is `x_src` and the lower column is `x_tgt`. Swap these columns for the source-end run of a reversed edge: the upper column is the lane and the lower column is the port.
    For two non-straight segments, `slotAbove(a, b)` means that `a` should precede `b`. It holds when the upper column of `a` equals the lower column of `b`. For two runs of the same reversed lane in one gap, use only this rule instead: the target end precedes the source end. The cycle fallback in routing-16 resolves incompatible constraints.
    The tie key is `(c, k, decl, run, index)`. For a right-going segment (`x_tgt > x_src`), use `(c, k) = (1, -x_src)`. Otherwise use `(0, x_src)`. Use the lowest declaration index on a trunk and the edge declaration index on a lane. Set `run = 1` for the target end of a reversed edge and 0 otherwise. `index` is the segment index in the gap.
    For slot assignment only, use the upper and lower columns in place of `x_src` and `x_tgt` in the tie key when an outer bundle is separate. An outer bundle is separate when it has at least two non-straight source-end runs of reversed edges and every other non-straight segment ends strictly to the left of the bundle. Compare the rightmost endpoint of each other segment with the leftmost endpoint of all source-end runs. Ignore straight segments in this test. This orders the return runs by lane, so nested runs need not cross. Do not change the columns used for jogs, precedence, or drawing.
- routing-16: Before numbering a gap, the phase MUST jog segments caught in a shared-column cycle, then MUST build the slot order, then MUST number slots front to back along that order. [just lean-parity]
    Two segments form a column swap when each must precede the other. Visit chain segments in descending pre-jog key order. Skip reversed runs and any segment that no longer participates in a swap.
    For a segment in a swap, find the nearest distinct source column on each side among chain segments with the same tail. Use the original columns for this search. Try the side toward the target first, then the other side. The jog column is the floor of the mean of the source and its neighbour. It MUST lie strictly between them and be absent from all current source and target columns in the gap. Use the first such column. If neither side works, keep the source column.
    Build the order from last to first. At each step, choose the greatest post-jog key among unplaced segments that need not precede another unplaced segment. If none qualify, choose the greatest remaining key to break the cycle. Then walk the order from first to last. Skip straight segments. Assign slot 0 if no earlier segment conflicts, or one plus the largest slot of an earlier conflicting segment otherwise.
- routing-17: `S_r` MUST be `max slot + 1` over the non-straight segments of the channel, or 0 when there are none. [just lean-parity]
- routing-18: Edges on a shared trunk MUST use one segment and one drawn line. They share one slot if the segment is not straight and take none if it is straight. [just lean-parity]
- routing-19: In the vector profile, a corner between segments of lengths `l1` and `l2` MUST have the radius `min(corner_radius, floor_div(min(l1, l2), 2))`. [just go-check]
- routing-20: In the cell profile, corners MUST be square and drawn with box-drawing glyphs. [just lean-parity]
    Every slot is one cell wide.

## Reversed-edge lanes

- routing-21: A reversed edge of a layered kind MUST be drawn from its original source `s` to its original target `t` as one route through `(px_s, s.y)`, `(px_s, cs)`, `(lane, cs)`, `(lane, ct)`, `(rt, ct)`, `(rt, t.y + t.h)`, `(px_t, t.y + t.h)`, with consecutive duplicates omitted. [just lean-parity]
    `px_s` is the top port of `s` and `px_t` the bottom port of `t` on this edge's chain. `rt` is the target-run column, the source-run column of the first chain edge: ordinarily `px_t`, but the `frame_left` gutter column of routing-05 and routing-37 when that edge leaves a top proxy at `t` through the gutter. The route therefore has six points when `rt = px_t`. The forward chain runs from `t` to `s`, so `rank[s] - rank[t] >= 1`, or `>= 2` when the edge is labelled (the rank phase). Hence `s` is never in rank 0, `t` is never in the last rank, and `s` and `t` never share a rank.
- routing-22: `cs` MUST be a slot line of gap `rank[s] - 1`, the gap below rank `rank[s] - 1` and above the rank of `s`, and `ct` MUST be a slot line of gap `rank[t]`, the gap below the rank of `t`. [just lean-parity]
    The source-end run from `px_s` to the lane is one routing segment of gap `rank[s] - 1` with `x_src = px_s`, `x_tgt = lane`, and `run = 0`. The target-end run from `rt` to the lane is one routing segment of gap `rank[t]` with `x_src = rt`, `x_tgt = lane`, and `run = 1`.
- routing-23: When `rank[s] = rank[t] + 1`, both runs MUST lie in one gap and MUST conflict there, because both reach the lane on the trailing side beyond their port columns (routing-24), so `cs` and `ct` MUST differ. Their order MUST be target-end above source-end (routing-15): `ct` MUST be the slot line of the lower slot index in that gap. [just lean-parity]
- routing-24: A reversed edge MUST use its owning region's trailing lane reservation when one exists. Otherwise the lane MUST lie on the trailing side (internal right), beyond the component's nodes. [just lean-parity]
    They do not lie beyond the top or bottom rank, because a route there would cross the interior ranks.
- routing-25: `R` MUST be `max over every node v of the component's proper graph (real, dummy, label, and border nodes) of (xr_v + E_v)`, where `E_v` is the loop extent (0 for a node without loops). [just lean-parity]
    No loop of `v` reaches past `xr_v + E_v`. Here `xr_v = x_v - floor_div(w_v, 2) + w_v` is the right border of node `v`, where `x_v` is its centre.
- routing-26: Let `lw_j` be the measured width of the label stack on the `j`-th unreserved reversed edge of the component in declaration order (0-based), or 0 when that edge has no label. The lane of the `i`-th unreserved reversed edge in declaration order MUST be `lane_i = R + slot + sum_{j=0}^{i-1} (2 * slot + lw_j)`. [just lean-parity]
    A label stack of width `lw_i`, with one `slot` of clearance on each side, fits between lane `i` and lane `i + 1`, and uniform widths `lw_j = W` reproduce `R + slot + i * (2 * slot + W)`. Reserved lanes inside regions and self-loop extents remain separate.
- routing-27: A reversed label MUST start at `left = lane_i + slot`. Its preferred top is `top0 = floor_div(cs + ct, 2) - floor_div(lh_i, 2)`. Use this top if it clears all crossing lines. Otherwise use the nearest clear top, breaking ties upward. [just lean-parity]
    For each end of each reversed edge `j`, let `x` be that end's port column and `y` its slot line. Include `y` when `min(x, lane_j) < left + lw_i` and `left <= max(x, lane_j)`.
    Let `c = floor_div(slot, 2)`. A line `y` blocks exactly the integer tops in `[y - lh_i - c + 1, y + c + 1)`.
    If `top0` is blocked, sort the `m` included lines by `y` and start `up` and `down` at `top0`. In descending order, whenever `y` blocks `up`, set `up = y - lh_i - c`. In ascending order, whenever `y` blocks `down`, set `down = y + c + 1`. Choose `up` if `top0 - up <= down - top0`, otherwise `down`. Apply layered-01 to the intermediates and the chosen rectangle.
    Each move skips only blocked tops. Both interval bounds follow `y`, so each sweep leaves all visited lines clear. After collecting the lines, the search takes `O(m log m)` time and `O(m)` space. The two sweeps make at most `2 * m` clearance checks in total. Lean also reverses the sorted list once.
    Use the measured width `lw_i` and height `lh_i` of the label stack. Its right edge stays at least one slot before the next lane. Keep the label node for ordering and separation, but do not draw the reversed chain.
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

## Final connections

These rules construct the candidate paths. After placing boxes and labels, apply the clear-channel rule in `spec/scene.md`. It can replace a detour, including an exterior return, without changing the direction, box placement or label reservation. A labelled return keeps its lane. In the vector profile on layered kinds, interior six-point orthogonal U-jogs and rectangular endpoint stubs whose painted wire endpoints match their dump endpoints are also collapsed when clear of boxes, group headings, labels, and new collinear route overlaps, strictly reducing bends without increasing crossings or Manhattan length.

## Tie-breaks

- routing-36: The routing phases MUST break ties by this table. [just lean-parity]
    |Phase|Deterministic rule|
    |---|---|
    |Port order|neighbour `x`, then neighbour declaration index|
    |Slot assignment|greatest ready key first, placing from the end; if blocked, greatest remaining key (routing-15 and routing-16)|
    |Cycle jog|descending pre-jog key, side toward the target first (routing-16)|
    |Reversed label|nearest clear top, then smaller top (routing-27)|
    |Reversed lanes|unreserved lane indices follow declaration order; region reservations use routing-24|
    |Self-loops|loop index follows declaration order at the node|
