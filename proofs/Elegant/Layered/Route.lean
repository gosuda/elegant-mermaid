import Elegant.Layered.RouteLanesB

set_option autoImplicit false

namespace Elegant
namespace Layered

export RouteImpl (route routePointsWith routePoints ProperShape CoordFacts IsReal boxRect edgesOf
  edgeAt pieceStart pieceEnd frameKind segConflict sourcePort targetPort
  GapDeclsDistinct reverseRunMid midOf runOf pieceOf routeOf reversedPoints laneRouteOf
  routeWithLanes routePointsWithLanes mapOk_zipped mapOk_mem
  dedupFrom dedup pieceOf_cases mapOk layerHeight
  ReversedLane LaneRouting routePointsWithLanes_mem)

theorem forward_route_orthogonal {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {r : Routing} {routes : List EdgeRoute} (hP : ProperShape p)
    (hr : route p layers x = .ok r)
    (h : routePointsWith slot p layers x y top r = .ok routes) :
    ∀ rt ∈ routes, Polyline.isOrthogonal rt.points = true :=
  RouteImpl.route_orthogonal_aux hP hr h

theorem route_orthogonal {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {reversed : List Bool} {widths : List Int}
    {lr : RouteImpl.LaneRouting} {routes : List EdgeRoute} (hP : ProperShape p)
    (hr : RouteImpl.routeWithLanes slot p layers x reversed widths = .ok lr)
    (h : RouteImpl.routePointsWithLanes slot p layers x y top lr = .ok routes) :
    ∀ rt ∈ routes, Polyline.isOrthogonal rt.points = true :=
  RouteImpl.laneSemantic_orthogonal hP hr h

theorem forward_route_endpoints_on_ports {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {r : Routing} {routes : List EdgeRoute}
    (hr : route p layers x = .ok r) (h : routePointsWith slot p layers x y top r = .ok routes) :
    ∀ rt ∈ routes, ∀ i₀ i₁, (edgesOf p rt.original).head? = some i₀ →
      (edgesOf p rt.original).getLast? = some i₁ →
      ∃ px qx, sourcePort p x i₀ = .ok px ∧ targetPort p x i₁ = .ok qx ∧
        (boxRect p x y (edgeAt p i₀).tail).x ≤ px ∧
        px ≤ (boxRect p x y (edgeAt p i₀).tail).x + (boxRect p x y (edgeAt p i₀).tail).w ∧
        (boxRect p x y (edgeAt p i₁).head).x ≤ qx ∧
        qx ≤ (boxRect p x y (edgeAt p i₁).head).x + (boxRect p x y (edgeAt p i₁).head).w ∧
        rt.points.head? = some ⟨px, if frameKind p (edgeAt p i₀).tail = -2 then
          (boxRect p x y (edgeAt p i₀).tail).y else
          (boxRect p x y (edgeAt p i₀).tail).y + (boxRect p x y (edgeAt p i₀).tail).h⟩ ∧
        rt.points.getLast? = some ⟨qx, (boxRect p x y (edgeAt p i₁).head).y⟩ :=
  RouteImpl.route_endpoints_aux hr h

theorem route_endpoints_on_ports {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {reversed : List Bool} {widths : List Int}
    {lr : RouteImpl.LaneRouting} {routes : List EdgeRoute}
    (hr : RouteImpl.routeWithLanes slot p layers x reversed widths = .ok lr)
    (h : RouteImpl.routePointsWithLanes slot p layers x y top lr = .ok routes) :
    ∀ rt ∈ routes, ∀ i₀ i₁, (edgesOf p rt.original).head? = some i₀ →
      (edgesOf p rt.original).getLast? = some i₁ →
      ∃ px qx,
        sourcePort p x i₀ = .ok px ∧ targetPort p x i₁ = .ok qx ∧
        (boxRect p x y (edgeAt p i₀).tail).x ≤ px ∧
        px ≤ (boxRect p x y (edgeAt p i₀).tail).x + (boxRect p x y (edgeAt p i₀).tail).w ∧
        (boxRect p x y (edgeAt p i₁).head).x ≤ qx ∧
        qx ≤ (boxRect p x y (edgeAt p i₁).head).x + (boxRect p x y (edgeAt p i₁).head).w ∧
        (if reversed.getD rt.original false then
          rt.points.head? = some ⟨qx, (boxRect p x y (edgeAt p i₁).head).y⟩ ∧
          rt.points.getLast? = some ⟨px, if frameKind p (edgeAt p i₀).tail = -2 then
            (boxRect p x y (edgeAt p i₀).tail).y else
            (boxRect p x y (edgeAt p i₀).tail).y + (boxRect p x y (edgeAt p i₀).tail).h⟩
        else
          rt.points.head? = some ⟨px, if frameKind p (edgeAt p i₀).tail = -2 then
            (boxRect p x y (edgeAt p i₀).tail).y else
            (boxRect p x y (edgeAt p i₀).tail).y + (boxRect p x y (edgeAt p i₀).tail).h⟩ ∧
          rt.points.getLast? = some ⟨qx, (boxRect p x y (edgeAt p i₁).head).y⟩) := by
  intro rt hrt i₀ i₁ h0 h1
  obtain ⟨base, hb, _, hlr⟩ := RouteImpl.routeWithLanes_spec hr
  have hports := RouteImpl.laneSemantic_endpoints hr h rt hrt i₀ i₁ h0 h1
  have hi0 := RouteImpl.mem_edgesOf (RouteImpl.mem_of_head' h0)
  have hi1 := RouteImpl.mem_edgesOf (List.mem_of_getLast? h1)
  have pr0 := RouteImpl.port_ranges hb hi0
  have pr1 := RouteImpl.port_ranges hb hi1
  have hp := (RouteImpl.route_spec hb).2.2.2.2.1
  refine ⟨base.sourceX.getD i₀ 0, base.targetX.getD i₁ 0,
    (hp i₀ hi0).1, (hp i₁ hi1).2, pr0.1, pr0.2.1, pr1.2.2.1, pr1.2.2.2, ?_⟩
  have hs : lr.routing.sourceX = base.sourceX := by rw [hlr]; rfl
  have ht : lr.routing.targetX = base.targetX := by rw [hlr]; rfl
  simpa only [hs, ht, RouteImpl.pieceStart, RouteImpl.pieceEnd, boxRect,
    RouteImpl.tailPortY] using hports

theorem forward_route_avoids_nodes {slot gap : Int} {rankGap : Nat → Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {r : Routing} {routes : List EdgeRoute} (hP : ProperShape p)
    (hr : route p layers x = .ok r) (h : routePointsWith slot p layers x y top r = .ok routes)
    (hF : CoordFacts p layers x y top r gap rankGap slot) :
    ∀ rt ∈ routes, ∀ i₀ i₁, (edgesOf p rt.original).head? = some i₀ →
      (edgesOf p rt.original).getLast? = some i₁ →
      ∀ v, v < p.nodes.length → IsReal p v → v ≠ (edgeAt p i₀).tail → v ≠ (edgeAt p i₁).head →
        ¬ Polyline.hitsRect rt.points (boxRect p x y v) :=
  RouteImpl.route_avoids_aux hP hr h hF

theorem forward_slots_separate_overlapping_segments {p : Proper} {layers : List (List Nat)}
    {x : List Int} {r : Routing} (hr : route p layers x = .ok r) :
    ∀ g ∈ r.gaps, ∀ s ∈ g.segments, ∀ t ∈ g.segments,
      (s.tail ≠ t.tail ∨ s.head ≠ t.head) → segConflict s t = true → s.slot ≠ t.slot :=
  RouteImpl.slots_separate_aux hr

theorem slots_separate_overlapping_segments {slot : Int} {p : Proper}
    {layers : List (List Nat)} {x : List Int} {reversed : List Bool} {widths : List Int}
    {lr : RouteImpl.LaneRouting}
    (hr : RouteImpl.routeWithLanes slot p layers x reversed widths = .ok lr) :
    ∀ g ∈ lr.routing.gaps, ∀ s ∈ g.segments, ∀ t ∈ g.segments,
      (s.tail ≠ t.tail ∨ s.head ≠ t.head) → segConflict s t = true → s.slot ≠ t.slot := by
  intro g hg s hs t ht hne hc
  apply RouteImpl.laneSlots_separate_overlapping_segments hr g hg s hs t ht ?_ hc
  intro heq
  subst heq
  simp at hne

theorem normalize_shape {g : Graph} {rank : List Int} {p : Proper}
    (h : normalize g rank = .ok p) : ProperShape p :=
  RouteImpl.normalize_shape h

theorem reverseRunMid_ne_of_slot_ne {slot : Int} {top heights : List Int} {r : Routing}
    {gap i j : Nat} (hslot : 1 ≤ slot)
    (hne : ((r.gaps.getD gap default).segments.getD i default).slot ≠
           ((r.gaps.getD gap default).segments.getD j default).slot) :
    RouteImpl.reverseRunMid slot top heights r gap i ≠ RouteImpl.reverseRunMid slot top heights r gap j :=
  RouteImpl.reverseRunMid_ne_of_slot_ne hslot hne

theorem midOf_eq_reverseRunMid (p : Proper) (slot : Int) (top heights : List Int) (r : Routing) (i : Nat) :
    RouteImpl.midOf p slot top heights r i = RouteImpl.reverseRunMid slot top heights r (RouteImpl.gapOf p i) (r.segment.getD i 0) :=
  rfl

theorem midOf_ne_of_slot_ne {p : Proper} {slot : Int} {top heights : List Int} {r : Routing}
    {i j : Nat} (hslot : 1 ≤ slot) (hgap : RouteImpl.gapOf p i = RouteImpl.gapOf p j)
    (hne : ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD i 0) default).slot ≠
           ((r.gaps.getD (RouteImpl.gapOf p j) default).segments.getD (r.segment.getD j 0) default).slot) :
    RouteImpl.midOf p slot top heights r i ≠ RouteImpl.midOf p slot top heights r j :=
  RouteImpl.midOf_ne_of_slot_ne hslot hgap hne

theorem slots_separate_trunk_coordinates {slot : Int} {top heights : List Int} {p : Proper}
    {layers : List (List Nat)} {x : List Int} {reversed : List Bool} {widths : List Int}
    {lr : RouteImpl.LaneRouting}
    (hr : RouteImpl.routeWithLanes slot p layers x reversed widths = .ok lr) :
    ∀ g ∈ lr.routing.gaps, ∀ s ∈ g.segments, ∀ t ∈ g.segments,
      (s.tail ≠ t.tail ∨ s.head ≠ t.head) → segConflict s t = true →
      ∀ (gap i j : Nat), lr.routing.gaps.getD gap default = g →
        g.segments.getD i default = s → g.segments.getD j default = t →
        RouteImpl.reverseRunMid slot top heights lr.routing gap i ≠
        RouteImpl.reverseRunMid slot top heights lr.routing gap j := by
  intro g hg s hs t ht hne hc gap i j hgap hsi htj
  have hne' : s ≠ t := by
    intro heq
    subst heq
    rcases hne with h1 | h2
    · exact h1 rfl
    · exact h2 rfl
  exact RouteImpl.laneTrunkCoordinates_separate hr g hg s hs t ht hne' hc gap i j hgap hsi htj

theorem slots_separate_trunk_coordinates_of_indices {slot : Int} {top heights : List Int} {p : Proper}
    {layers : List (List Nat)} {x : List Int} {reversed : List Bool} {widths : List Int}
    {lr : RouteImpl.LaneRouting}
    (hr : RouteImpl.routeWithLanes slot p layers x reversed widths = .ok lr)
    {gap : Nat} (hgap : gap < lr.routing.gaps.length)
    {i j : Nat}
    (hi : i < (lr.routing.gaps.getD gap default).segments.length)
    (hj : j < (lr.routing.gaps.getD gap default).segments.length)
    (hne : ((lr.routing.gaps.getD gap default).segments.getD i default).tail ≠
           ((lr.routing.gaps.getD gap default).segments.getD j default).tail ∨
           ((lr.routing.gaps.getD gap default).segments.getD i default).head ≠
           ((lr.routing.gaps.getD gap default).segments.getD j default).head)
    (hc : segConflict ((lr.routing.gaps.getD gap default).segments.getD i default)
                      ((lr.routing.gaps.getD gap default).segments.getD j default) = true) :
    RouteImpl.reverseRunMid slot top heights lr.routing gap i ≠
    RouteImpl.reverseRunMid slot top heights lr.routing gap j := by
  have hg_eq : lr.routing.gaps.getD gap default = lr.routing.gaps[gap] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgap, Option.getD_some]
  have hg : lr.routing.gaps.getD gap default ∈ lr.routing.gaps := by
    rw [hg_eq]
    exact List.getElem_mem hgap
  have hi' : i < lr.routing.gaps[gap].segments.length := by
    rw [← hg_eq]
    exact hi
  have hj' : j < lr.routing.gaps[gap].segments.length := by
    rw [← hg_eq]
    exact hj
  have hget_i : lr.routing.gaps[gap].segments.getD i default = lr.routing.gaps[gap].segments[i] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  have hget_j : lr.routing.gaps[gap].segments.getD j default = lr.routing.gaps[gap].segments[j] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
  have hsi_mem : (lr.routing.gaps.getD gap default).segments.getD i default ∈ (lr.routing.gaps.getD gap default).segments := by
    rw [hg_eq, hget_i]
    exact List.getElem_mem hi'
  have htj_mem : (lr.routing.gaps.getD gap default).segments.getD j default ∈ (lr.routing.gaps.getD gap default).segments := by
    rw [hg_eq, hget_j]
    exact List.getElem_mem hj'
  exact slots_separate_trunk_coordinates hr (lr.routing.gaps.getD gap default) hg
    ((lr.routing.gaps.getD gap default).segments.getD i default) hsi_mem
    ((lr.routing.gaps.getD gap default).segments.getD j default) htj_mem
    hne hc gap i j rfl rfl rfl

theorem forward_slots_separate_trunk_coordinates {p : Proper} {layers : List (List Nat)}
    {x top heights : List Int} {r : Routing} {slot : Int}
    (hr : route p layers x = .ok r) (hslot : 1 ≤ slot)
    {gap : Nat} (hgap : gap < r.gaps.length)
    {i j : Nat}
    (hi : i < (r.gaps.getD gap default).segments.length)
    (hj : j < (r.gaps.getD gap default).segments.length)
    (hne : ((r.gaps.getD gap default).segments.getD i default).tail ≠
           ((r.gaps.getD gap default).segments.getD j default).tail ∨
           ((r.gaps.getD gap default).segments.getD i default).head ≠
           ((r.gaps.getD gap default).segments.getD j default).head)
    (hc : segConflict ((r.gaps.getD gap default).segments.getD i default)
                      ((r.gaps.getD gap default).segments.getD j default) = true) :
    RouteImpl.reverseRunMid slot top heights r gap i ≠
    RouteImpl.reverseRunMid slot top heights r gap j := by
  have hg_eq : r.gaps.getD gap default = r.gaps[gap] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgap, Option.getD_some]
  have hg : r.gaps.getD gap default ∈ r.gaps := by
    rw [hg_eq]
    exact List.getElem_mem hgap
  have hi' : i < r.gaps[gap].segments.length := by
    rw [← hg_eq]
    exact hi
  have hj' : j < r.gaps[gap].segments.length := by
    rw [← hg_eq]
    exact hj
  have hget_i : r.gaps[gap].segments.getD i default = r.gaps[gap].segments[i] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  have hget_j : r.gaps[gap].segments.getD j default = r.gaps[gap].segments[j] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
  have hsi_mem : (r.gaps.getD gap default).segments.getD i default ∈ (r.gaps.getD gap default).segments := by
    rw [hg_eq, hget_i]
    exact List.getElem_mem hi'
  have htj_mem : (r.gaps.getD gap default).segments.getD j default ∈ (r.gaps.getD gap default).segments := by
    rw [hg_eq, hget_j]
    exact List.getElem_mem hj'
  have hslot_ne := forward_slots_separate_overlapping_segments hr (r.gaps.getD gap default) hg
    ((r.gaps.getD gap default).segments.getD i default) hsi_mem
    ((r.gaps.getD gap default).segments.getD j default) htj_mem hne hc
  exact RouteImpl.reverseRunMid_ne_of_slot_ne hslot hslot_ne

theorem midOf_eq_of_segment_eq (p : Proper) (slot : Int) (top heights : List Int) (r : Routing)
    {i j : Nat} (hgap : RouteImpl.gapOf p i = RouteImpl.gapOf p j)
    (hseg : r.segment.getD i 0 = r.segment.getD j 0) :
    RouteImpl.midOf p slot top heights r i = RouteImpl.midOf p slot top heights r j :=
  RouteImpl.midOf_eq_of_segment_eq p slot top heights r hgap hseg

theorem route_segment_getD {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r) {i : Nat} (hi : i < p.edges.length) :
    r.segment.getD i 0 = (RouteImpl.gapKeys p (RouteImpl.gapOf p i)).idxOf (RouteImpl.segKey p i) :=
  RouteImpl.route_segment_getD hr hi

theorem route_segment_eq_iff_segKey_eq {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r)
    {i j : Nat} (hi : i < p.edges.length) (hj : j < p.edges.length)
    (hgap : RouteImpl.gapOf p i = RouteImpl.gapOf p j) :
    r.segment.getD i 0 = r.segment.getD j 0 ↔ RouteImpl.segKey p i = RouteImpl.segKey p j :=
  RouteImpl.route_segment_eq_iff_segKey_eq hr hi hj hgap

theorem midOf_eq_of_segKey_eq {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r)
    (slot : Int) (top heights : List Int)
    {i j : Nat} (hi : i < p.edges.length) (hj : j < p.edges.length)
    (hgap : RouteImpl.gapOf p i = RouteImpl.gapOf p j) (hkey : RouteImpl.segKey p i = RouteImpl.segKey p j) :
    RouteImpl.midOf p slot top heights r i = RouteImpl.midOf p slot top heights r j :=
  RouteImpl.midOf_eq_of_segKey_eq hr slot top heights hi hj hgap hkey

theorem route_segment_tail_head {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r)
    {i : Nat} (hi : i < p.edges.length) (hg : RouteImpl.gapOf p i + 1 < layers.length) :
    ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD i 0) default).tail = (edgeAt p i).tail ∧
    ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD i 0) default).head = (edgeAt p i).head :=
  RouteImpl.route_segment_tail_head hr hi hg

theorem route_segments_tail_head_ne_iff_segKey_ne {p : Proper} {layers : List (List Nat)}
    {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r)
    {i j : Nat} (hi : i < p.edges.length) (hj : j < p.edges.length)
    (hgap : RouteImpl.gapOf p i = RouteImpl.gapOf p j) (hg : RouteImpl.gapOf p i + 1 < layers.length) :
    (((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD i 0) default).tail ≠
     ((r.gaps.getD (RouteImpl.gapOf p j) default).segments.getD (r.segment.getD j 0) default).tail ∨
     ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD i 0) default).head ≠
     ((r.gaps.getD (RouteImpl.gapOf p j) default).segments.getD (r.segment.getD j 0) default).head) ↔
    RouteImpl.segKey p i ≠ RouteImpl.segKey p j :=
  RouteImpl.route_segments_tail_head_ne_iff_segKey_ne hr hi hj hgap hg

theorem forward_midOf_ne_of_segKey_ne {p : Proper} {layers : List (List Nat)}
    {x top heights : List Int} {r : Routing} {slot : Int}
    (hr : route p layers x = .ok r) (hslot : 1 ≤ slot)
    {i j : Nat} (hi : i < p.edges.length) (hj : j < p.edges.length)
    (hgap : RouteImpl.gapOf p i = RouteImpl.gapOf p j) (hg : RouteImpl.gapOf p i + 1 < layers.length)
    (hkey_ne : RouteImpl.segKey p i ≠ RouteImpl.segKey p j)
    (hc : segConflict ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD i 0) default)
                      ((r.gaps.getD (RouteImpl.gapOf p j) default).segments.getD (r.segment.getD j 0) default) = true) :
    RouteImpl.midOf p slot top heights r i ≠ RouteImpl.midOf p slot top heights r j := by
  obtain ⟨hl, _, _, _, _, hgaps, _⟩ := RouteImpl.route_spec hr
  have hgap_len : r.gaps.length = layers.length - 1 := by
    rw [hgaps]
    simp
  have hgap_lt : RouteImpl.gapOf p i < r.gaps.length := by
    rw [hgap_len]
    omega
  have hsegi_lt := RouteImpl.route_segment_lt_gap_segments_length hr hi hg
  have hgj : RouteImpl.gapOf p j + 1 < layers.length := by rwa [← hgap]
  have hsegj_lt := RouteImpl.route_segment_lt_gap_segments_length hr hj hgj
  have hne := (RouteImpl.route_segments_tail_head_ne_iff_segKey_ne hr hi hj hgap hg).mpr hkey_ne
  rw [midOf_eq_reverseRunMid, midOf_eq_reverseRunMid, ← hgap]
  have hsegj_lt' : r.segment.getD j 0 < (r.gaps.getD (RouteImpl.gapOf p i) default).segments.length := by
    rwa [hgap]
  have hne' : ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD i 0) default).tail ≠
              ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD j 0) default).tail ∨
              ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD i 0) default).head ≠
              ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD j 0) default).head := by
    rwa [← hgap] at hne
  have hc' : segConflict ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD i 0) default)
                         ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD j 0) default) = true := by
    rwa [← hgap] at hc
  exact forward_slots_separate_trunk_coordinates hr hslot hgap_lt hsegi_lt hsegj_lt' hne' hc'

theorem midOf_ne_of_lane_segments {slot : Int} {top heights : List Int} {p : Proper}
    {layers : List (List Nat)} {x : List Int} {reversed : List Bool} {widths : List Int}
    {lr : RouteImpl.LaneRouting}
    (hr : RouteImpl.routeWithLanes slot p layers x reversed widths = .ok lr)
    {e1 e2 : Nat}
    (hgap : RouteImpl.gapOf p e1 = RouteImpl.gapOf p e2)
    (hgap_lt : RouteImpl.gapOf p e1 < lr.routing.gaps.length)
    (hi : lr.routing.segment.getD e1 0 < (lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.length)
    (hj : lr.routing.segment.getD e2 0 < (lr.routing.gaps.getD (RouteImpl.gapOf p e2) default).segments.length)
    (hne : ((lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.getD (lr.routing.segment.getD e1 0) default).tail ≠
           ((lr.routing.gaps.getD (RouteImpl.gapOf p e2) default).segments.getD (lr.routing.segment.getD e2 0) default).tail ∨
           ((lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.getD (lr.routing.segment.getD e1 0) default).head ≠
           ((lr.routing.gaps.getD (RouteImpl.gapOf p e2) default).segments.getD (lr.routing.segment.getD e2 0) default).head)
    (hc : segConflict ((lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.getD (lr.routing.segment.getD e1 0) default)
                      ((lr.routing.gaps.getD (RouteImpl.gapOf p e2) default).segments.getD (lr.routing.segment.getD e2 0) default) = true) :
    RouteImpl.midOf p slot top heights lr.routing e1 ≠
    RouteImpl.midOf p slot top heights lr.routing e2 := by
  rw [midOf_eq_reverseRunMid, midOf_eq_reverseRunMid, ← hgap]
  have hj' : lr.routing.segment.getD e2 0 < (lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.length := by
    rwa [hgap]
  have hne' : ((lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.getD (lr.routing.segment.getD e1 0) default).tail ≠
              ((lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.getD (lr.routing.segment.getD e2 0) default).tail ∨
              ((lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.getD (lr.routing.segment.getD e1 0) default).head ≠
              ((lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.getD (lr.routing.segment.getD e2 0) default).head := by
    rwa [← hgap] at hne
  have hc' : segConflict ((lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.getD (lr.routing.segment.getD e1 0) default)
                         ((lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.getD (lr.routing.segment.getD e2 0) default) = true := by
    rwa [← hgap] at hc
  exact slots_separate_trunk_coordinates_of_indices hr hgap_lt hi hj' hne' hc'

/-- A point lies on the closed axis-aligned segment between `a` and `b`. -/
def onSegment (a b p : Point) : Prop :=
  p = a ∨ p = b ∨
  (a.x = b.x ∧ p.x = a.x ∧ min a.y b.y ≤ p.y ∧ p.y ≤ max a.y b.y) ∨
  (a.y = b.y ∧ p.y = a.y ∧ min a.x b.x ≤ p.x ∧ p.x ≤ max a.x b.x)

theorem onSegment_left (a b : Point) : onSegment a b a := Or.inl rfl
theorem onSegment_right (a b : Point) : onSegment a b b := Or.inr (Or.inl rfl)

theorem onSegment_comm (a b p : Point) : onSegment a b p ↔ onSegment b a p := by
  unfold onSegment
  have hminy : min a.y b.y = min b.y a.y := Int.min_comm a.y b.y
  have hmaxy : max a.y b.y = max b.y a.y := Int.max_comm a.y b.y
  have hminx : min a.x b.x = min b.x a.x := Int.min_comm a.x b.x
  have hmaxx : max a.x b.x = max b.x a.x := Int.max_comm a.x b.x
  constructor
  · rintro (rfl | rfl | ⟨hx, hpx, hy1, hy2⟩ | ⟨hy, hpy, hx1, hx2⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · rw [hminy] at hy1
      rw [hmaxy] at hy2
      exact Or.inr (Or.inr (Or.inl ⟨hx.symm, hpx.trans hx, hy1, hy2⟩))
    · rw [hminx] at hx1
      rw [hmaxx] at hx2
      exact Or.inr (Or.inr (Or.inr ⟨hy.symm, hpy.trans hy, hx1, hx2⟩))
  · rintro (rfl | rfl | ⟨hx, hpx, hy1, hy2⟩ | ⟨hy, hpy, hx1, hx2⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · rw [← hminy] at hy1
      rw [← hmaxy] at hy2
      exact Or.inr (Or.inr (Or.inl ⟨hx.symm, hpx.trans hx, hy1, hy2⟩))
    · rw [← hminx] at hx1
      rw [← hmaxx] at hx2
      exact Or.inr (Or.inr (Or.inr ⟨hy.symm, hpy.trans hy, hx1, hx2⟩))

/-- A point lies on an orthogonal polyline (either as a vertex or along one of its segments). -/
def onPolyline : List Point → Point → Prop
  | [], _ => False
  | [a], p => p = a
  | a :: b :: rest, p => onSegment a b p ∨ onPolyline (b :: rest) p

theorem onPolyline_head (a : Point) (rest : List Point) : onPolyline (a :: rest) a := by
  cases rest with
  | nil => rfl
  | cons b bs => exact Or.inl (Or.inl rfl)

theorem onPolyline_next (a b : Point) (rest : List Point) : onPolyline (a :: b :: rest) b :=
  Or.inl (Or.inr (Or.inl rfl))

theorem mem_onPolyline {pts : List Point} {p : Point} (hp : p ∈ pts) : onPolyline pts p := by
  induction pts with
  | nil => contradiction
  | cons a rest ih =>
    rcases List.mem_cons.mp hp with heq | hmem
    · subst heq
      exact onPolyline_head _ rest
    · cases rest with
      | nil => contradiction
      | cons b bs => exact Or.inr (ih hmem)

theorem onPolyline_append_left {l1 l2 : List Point} {p : Point} (hl1 : l1 ≠ [])
    (h : onPolyline l1 p) : onPolyline (l1 ++ l2) p := by
  induction l1 with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases l2 with
      | nil => exact h
      | cons b bs => exact Or.inl (Or.inl h)
    | cons b bs =>
      rcases show onSegment a b p ∨ onPolyline (b :: bs) p from h with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (ih (by simp) h2)

theorem onPolyline_append_right {l1 l2 : List Point} {p : Point} (hl2 : l2 ≠ [])
    (h : onPolyline l2 p) : onPolyline (l1 ++ l2) p := by
  induction l1 with
  | nil =>
    simp only [List.nil_append]
    exact h
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases l2 with
      | nil => contradiction
      | cons b bs => exact Or.inr h
    | cons b bs => exact Or.inr ih

theorem onPolyline_flatten {pcs : List (List Point)} {pc : List Point} {p : Point}
    (hmem : pc ∈ pcs) (hpc : pc ≠ []) (h : onPolyline pc p) :
    onPolyline pcs.flatten p := by
  induction pcs with
  | nil => contradiction
  | cons c cs ih =>
    rcases List.mem_cons.mp hmem with heq | hmem_cs
    · subst heq
      rw [List.flatten_cons]
      exact onPolyline_append_left hpc h
    · rw [List.flatten_cons]
      have ih_cs := ih hmem_cs
      have hcs : cs.flatten ≠ [] := by
        intro hempty
        rw [hempty] at ih_cs
        exact ih_cs
      exact onPolyline_append_right hcs ih_cs

theorem onSegment_self (q p : Point) : onSegment q q p ↔ p = q := by
  unfold onSegment
  simp only [Int.min_self, Int.max_self]
  constructor
  · rintro (rfl | rfl | ⟨_, hx, hy1, hy2⟩ | ⟨_, hy, hx1, hx2⟩)
    · rfl
    · rfl
    · cases p <;> cases q <;> simp only [Point.mk.injEq] at hx hy1 hy2 ⊢ <;> omega
    · cases p <;> cases q <;> simp only [Point.mk.injEq] at hy hx1 hx2 ⊢ <;> omega
  · rintro rfl
    exact Or.inl rfl

theorem onPolyline_dedupFrom (q : Point) (qs : List Point) (p : Point) :
    onPolyline (q :: dedupFrom q qs) p ↔ onPolyline (q :: qs) p := by
  induction qs generalizing q with
  | nil =>
    simp only [dedupFrom]
  | cons b bs ih =>
    by_cases hq : b = q
    · subst b
      simp only [dedupFrom, ite_true]
      rw [ih q]
      dsimp only [onPolyline]
      rw [onSegment_self]
      constructor
      · intro h
        exact Or.inr h
      · rintro (heq | h)
        · rw [heq]
          exact onPolyline_head q bs
        · exact h
    · simp only [dedupFrom, hq, ite_false]
      dsimp only [onPolyline]
      rw [ih b]

theorem onPolyline_dedup (l : List Point) (p : Point) :
    onPolyline (dedup l) p ↔ onPolyline l p := by
  cases l with
  | nil => rfl
  | cons q qs =>
    simp only [dedup]
    exact onPolyline_dedupFrom q qs p

theorem pieceOf_ne_nil {p : Proper} {slot : Int} {y top heights : List Int}
    {r : Routing} {i : Nat} {pc : List Point}
    (h : pieceOf p slot y top heights r i = .ok pc) : pc ≠ [] := by
  rcases pieceOf_cases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp

theorem pieceOf_trunk_mem {p : Proper} {slot : Int} {y top heights : List Int}
    {r : Routing} {i : Nat} {pc : List Point}
    (h : pieceOf p slot y top heights r i = .ok pc)
    (hne : runOf r i ≠ r.targetX.getD i 0) :
    ⟨runOf r i, midOf p slot top heights r i⟩ ∈ pc := by
  rcases pieceOf_cases h with ⟨_, heq⟩ | ⟨rfl, _⟩
  · exact False.elim (hne heq)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inr (Or.inl True.intro))

theorem pieceOf_onPolyline_trunk_of_ne {p : Proper} {slot : Int} {y top heights : List Int}
    {r : Routing} {i : Nat} {pc : List Point}
    (h : pieceOf p slot y top heights r i = .ok pc)
    (hne : runOf r i ≠ r.targetX.getD i 0) :
    onPolyline pc ⟨runOf r i, midOf p slot top heights r i⟩ := by
  rcases pieceOf_cases h with ⟨_, heq⟩ | ⟨rfl, _⟩
  · exact False.elim (hne heq)
  · dsimp only [onPolyline]
    exact Or.inr (Or.inl (onSegment_right _ _))

theorem pieceOf_onPolyline_trunk {p : Proper} {slot : Int} {y top heights : List Int}
    {r : Routing} {i : Nat} {pc : List Point}
    (h : pieceOf p slot y top heights r i = .ok pc)
    (hbounds : (pieceStart p y r i).y ≤ midOf p slot top heights r i ∧
               midOf p slot top heights r i ≤ (pieceEnd p y r i).y) :
    onPolyline pc ⟨runOf r i, midOf p slot top heights r i⟩ := by
  rcases pieceOf_cases h with ⟨rfl, hrun⟩ | ⟨rfl, _⟩
  · dsimp only [onPolyline]
    apply Or.inr
    apply Or.inl
    unfold onSegment
    apply Or.inr; apply Or.inr; apply Or.inl
    dsimp only [pieceStart, pieceEnd] at hbounds ⊢
    exact ⟨hrun, rfl, by omega, by omega⟩
  · dsimp only [onPolyline]
    exact Or.inr (Or.inl (onSegment_right _ _))

theorem mapOk_mem_of_mem {α β : Type} (f : α → Except LayoutError β) :
    ∀ (l : List α) (ys : List β), mapOk f l = .ok ys → ∀ a ∈ l, ∃ b ∈ ys, f a = .ok b
  | [], ys, h, a, ha => by
    simp only [mapOk, Except.ok.injEq] at h
    subst h
    simp at ha
  | x :: xs, ys, h, a, ha => by
    simp only [mapOk] at h
    split at h
    · simp at h
    · next b hb =>
      split at h
      · simp at h
      · next bs hbs =>
        simp only [Except.ok.injEq] at h
        subst h
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨b, by simp, hb⟩
        · obtain ⟨b', hmem', hf'⟩ := mapOk_mem_of_mem f xs bs hbs a ha
          exact ⟨b', by simp [hmem'], hf'⟩

theorem mapOk_mem_result {α β : Type} (f : α → Except LayoutError β)
    {l : List α} {ys : List β} (h : mapOk f l = .ok ys)
    {a : α} (ha : a ∈ l) {b : β} (hb : f a = .ok b) : b ∈ ys := by
  obtain ⟨b', hmem, hb'⟩ := mapOk_mem_of_mem f l ys h a ha
  rw [hb] at hb'
  cases hb'
  exact hmem

theorem routeOf_original {p : Proper} {slot : Int} {y top heights : List Int}
    {r : Routing} {o : Nat} {rt : EdgeRoute}
    (h : routeOf p slot y top heights r o = .ok rt) : rt.original = o := by
  unfold routeOf at h
  split at h
  · contradiction
  · simp only [Except.ok.injEq] at h
    subst h
    rfl

theorem routePointsWith_mem {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {r : Routing} {routes : List EdgeRoute}
    (h : routePointsWith slot p layers x y top r = .ok routes)
    {rt : EdgeRoute} (hrt : rt ∈ routes) :
    rt.original < p.chains.length ∧
      routeOf p slot y top (layers.map (layerHeight p)) r rt.original = .ok rt := by
  unfold routePointsWith at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · obtain ⟨o, ho, hro⟩ := mapOk_mem _ _ routes h rt hrt
      simp only [List.mem_range] at ho
      have hor := routeOf_original hro
      subst hor
      exact ⟨ho, hro⟩

theorem routeOf_onPolyline_of_piece {p : Proper} {slot : Int} {y top heights : List Int}
    {r : Routing} {o : Nat} {rt : EdgeRoute}
    (h : routeOf p slot y top heights r o = .ok rt)
    {i : Nat} (hi : i ∈ edgesOf p o)
    {pc : List Point} (hpc : pieceOf p slot y top heights r i = .ok pc)
    {pt : Point} (hpt : onPolyline pc pt) :
    onPolyline rt.points pt := by
  unfold routeOf at h
  split at h
  · contradiction
  · rename_i pcs hpcs
    simp only [Except.ok.injEq] at h
    subst h
    rw [onPolyline_dedup]
    have hpc_mem := mapOk_mem_result (pieceOf p slot y top heights r) hpcs hi hpc
    exact onPolyline_flatten hpc_mem (pieceOf_ne_nil hpc) hpt

theorem routeOf_onPolyline_trunk {p : Proper} {slot : Int} {y top heights : List Int}
    {r : Routing} {o : Nat} {rt : EdgeRoute}
    (h : routeOf p slot y top heights r o = .ok rt)
    {i : Nat} (hi : i ∈ edgesOf p o)
    {pc : List Point} (hpc : pieceOf p slot y top heights r i = .ok pc)
    (hbounds : (pieceStart p y r i).y ≤ midOf p slot top heights r i ∧
               midOf p slot top heights r i ≤ (pieceEnd p y r i).y) :
    onPolyline rt.points ⟨runOf r i, midOf p slot top heights r i⟩ :=
  routeOf_onPolyline_of_piece h hi hpc (pieceOf_onPolyline_trunk hpc hbounds)

theorem routeOf_onPolyline_trunk_of_ne {p : Proper} {slot : Int} {y top heights : List Int}
    {r : Routing} {o : Nat} {rt : EdgeRoute}
    (h : routeOf p slot y top heights r o = .ok rt)
    {i : Nat} (hi : i ∈ edgesOf p o)
    {pc : List Point} (hpc : pieceOf p slot y top heights r i = .ok pc)
    (hne : runOf r i ≠ r.targetX.getD i 0) :
    onPolyline rt.points ⟨runOf r i, midOf p slot top heights r i⟩ :=
  routeOf_onPolyline_of_piece h hi hpc (pieceOf_onPolyline_trunk_of_ne hpc hne)

theorem routePointsWith_forward_onPolyline_trunk_of_ne {slot : Int} {p : Proper}
    {layers : List (List Nat)} {x y top : List Int} {r : Routing}
    {routes : List EdgeRoute}
    (h : routePointsWith slot p layers x y top r = .ok routes)
    {rt : EdgeRoute} (hrt : rt ∈ routes)
    {i : Nat} (hi : i ∈ edgesOf p rt.original)
    {pc : List Point}
    (hpc : pieceOf p slot y top (layers.map (layerHeight p)) r i = .ok pc)
    (hne : runOf r i ≠ r.targetX.getD i 0) :
    onPolyline rt.points ⟨runOf r i, midOf p slot top (layers.map (layerHeight p)) r i⟩ := by
  obtain ⟨_, he⟩ := routePointsWith_mem h hrt
  exact routeOf_onPolyline_trunk_of_ne he hi hpc hne

theorem routePointsWith_forward_onPolyline_trunk {slot : Int} {p : Proper}
    {layers : List (List Nat)} {x y top : List Int} {r : Routing}
    {routes : List EdgeRoute}
    (h : routePointsWith slot p layers x y top r = .ok routes)
    {rt : EdgeRoute} (hrt : rt ∈ routes)
    {i : Nat} (hi : i ∈ edgesOf p rt.original)
    {pc : List Point}
    (hpc : pieceOf p slot y top (layers.map (layerHeight p)) r i = .ok pc)
    (hbounds : (pieceStart p y r i).y ≤ midOf p slot top (layers.map (layerHeight p)) r i ∧
               midOf p slot top (layers.map (layerHeight p)) r i ≤ (pieceEnd p y r i).y) :
    onPolyline rt.points ⟨runOf r i, midOf p slot top (layers.map (layerHeight p)) r i⟩ := by
  obtain ⟨_, he⟩ := routePointsWith_mem h hrt
  exact routeOf_onPolyline_trunk he hi hpc hbounds

theorem reversedPoints_has_source_trunk (slot : Int) (p : Proper) (y top heights : List Int)
    (r : Routing) (run : ReversedLane) :
    ⟨run.lane, reverseRunMid slot top heights r run.sourceGap run.sourceSegment⟩ ∈
      reversedPoints slot p y top heights r run := by
  dsimp only [reversedPoints]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inr (Or.inr (Or.inl True.intro))

theorem reversedPoints_onPolyline_source_trunk (slot : Int) (p : Proper) (y top heights : List Int)
    (r : Routing) (run : ReversedLane) :
    onPolyline (reversedPoints slot p y top heights r run)
      ⟨run.lane, reverseRunMid slot top heights r run.sourceGap run.sourceSegment⟩ :=
  mem_onPolyline (reversedPoints_has_source_trunk slot p y top heights r run)

theorem reversedPoints_has_target_trunk (slot : Int) (p : Proper) (y top heights : List Int)
    (r : Routing) (run : ReversedLane) :
    ⟨run.lane, reverseRunMid slot top heights r run.targetGap run.targetSegment⟩ ∈
      reversedPoints slot p y top heights r run := by
  dsimp only [reversedPoints]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inr (Or.inr (Or.inr (Or.inl True.intro)))

theorem reversedPoints_onPolyline_target_trunk (slot : Int) (p : Proper) (y top heights : List Int)
    (r : Routing) (run : ReversedLane) :
    onPolyline (reversedPoints slot p y top heights r run)
      ⟨run.lane, reverseRunMid slot top heights r run.targetGap run.targetSegment⟩ :=
  mem_onPolyline (reversedPoints_has_target_trunk slot p y top heights r run)

theorem laneRouteOf_reversed_onPolyline_source_trunk {slot : Int} {p : Proper}
    {y top heights : List Int} {r : LaneRouting} {o : Nat} {run : ReversedLane} {rt : EdgeRoute}
    (hs : r.runs.find? (fun run => run.original == o) = some run)
    (h : laneRouteOf slot p y top heights r o = .ok rt) :
    onPolyline rt.points ⟨run.lane, reverseRunMid slot top heights r.routing run.sourceGap run.sourceSegment⟩ := by
  unfold laneRouteOf at h
  rw [hs] at h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    rw [onPolyline_dedup]
    exact reversedPoints_onPolyline_source_trunk slot p y top heights r.routing run
  · contradiction

theorem laneRouteOf_reversed_onPolyline_target_trunk {slot : Int} {p : Proper}
    {y top heights : List Int} {r : LaneRouting} {o : Nat} {run : ReversedLane} {rt : EdgeRoute}
    (hs : r.runs.find? (fun run => run.original == o) = some run)
    (h : laneRouteOf slot p y top heights r o = .ok rt) :
    onPolyline rt.points ⟨run.lane, reverseRunMid slot top heights r.routing run.targetGap run.targetSegment⟩ := by
  unfold laneRouteOf at h
  rw [hs] at h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    rw [onPolyline_dedup]
    exact reversedPoints_onPolyline_target_trunk slot p y top heights r.routing run
  · contradiction

theorem routePointsWithLanes_forward_onPolyline_trunk_of_ne {slot : Int} {p : Proper}
    {layers : List (List Nat)} {x y top : List Int} {lr : RouteImpl.LaneRouting}
    {routes : List EdgeRoute}
    (h : routePointsWithLanes slot p layers x y top lr = .ok routes)
    {rt : EdgeRoute} (hrt : rt ∈ routes)
    (hf : lr.runs.find? (fun run => run.original == rt.original) = none)
    {i : Nat} (hi : i ∈ edgesOf p rt.original)
    {pc : List Point}
    (hpc : pieceOf p slot y top (layers.map (layerHeight p)) lr.routing i = .ok pc)
    (hne : runOf lr.routing i ≠ lr.routing.targetX.getD i 0) :
    onPolyline rt.points ⟨runOf lr.routing i, midOf p slot top (layers.map (layerHeight p)) lr.routing i⟩ := by
  obtain ⟨_, he⟩ := routePointsWithLanes_mem h hrt
  unfold laneRouteOf at he
  rw [hf] at he
  dsimp only at he
  exact routeOf_onPolyline_trunk_of_ne he hi hpc hne

theorem routePointsWithLanes_forward_onPolyline_trunk {slot : Int} {p : Proper}
    {layers : List (List Nat)} {x y top : List Int} {lr : RouteImpl.LaneRouting}
    {routes : List EdgeRoute}
    (h : routePointsWithLanes slot p layers x y top lr = .ok routes)
    {rt : EdgeRoute} (hrt : rt ∈ routes)
    (hf : lr.runs.find? (fun run => run.original == rt.original) = none)
    {i : Nat} (hi : i ∈ edgesOf p rt.original)
    {pc : List Point}
    (hpc : pieceOf p slot y top (layers.map (layerHeight p)) lr.routing i = .ok pc)
    (hbounds : (pieceStart p y lr.routing i).y ≤ midOf p slot top (layers.map (layerHeight p)) lr.routing i ∧
               midOf p slot top (layers.map (layerHeight p)) lr.routing i ≤ (pieceEnd p y lr.routing i).y) :
    onPolyline rt.points ⟨runOf lr.routing i, midOf p slot top (layers.map (layerHeight p)) lr.routing i⟩ := by
  obtain ⟨_, he⟩ := routePointsWithLanes_mem h hrt
  unfold laneRouteOf at he
  rw [hf] at he
  dsimp only at he
  exact routeOf_onPolyline_trunk he hi hpc hbounds

theorem routePointsWithLanes_reversed_onPolyline_source_trunk {slot : Int} {p : Proper}
    {layers : List (List Nat)} {x y top : List Int} {lr : RouteImpl.LaneRouting}
    {routes : List EdgeRoute}
    (h : routePointsWithLanes slot p layers x y top lr = .ok routes)
    {rt : EdgeRoute} (hrt : rt ∈ routes) {run : ReversedLane}
    (hs : lr.runs.find? (fun run => run.original == rt.original) = some run) :
    onPolyline rt.points ⟨run.lane, reverseRunMid slot top (layers.map (layerHeight p)) lr.routing run.sourceGap run.sourceSegment⟩ := by
  obtain ⟨_, he⟩ := routePointsWithLanes_mem h hrt
  exact laneRouteOf_reversed_onPolyline_source_trunk hs he

theorem routePointsWithLanes_reversed_onPolyline_target_trunk {slot : Int} {p : Proper}
    {layers : List (List Nat)} {x y top : List Int} {lr : RouteImpl.LaneRouting}
    {routes : List EdgeRoute}
    (h : routePointsWithLanes slot p layers x y top lr = .ok routes)
    {rt : EdgeRoute} (hrt : rt ∈ routes) {run : ReversedLane}
    (hs : lr.runs.find? (fun run => run.original == rt.original) = some run) :
    onPolyline rt.points ⟨run.lane, reverseRunMid slot top (layers.map (layerHeight p)) lr.routing run.targetGap run.targetSegment⟩ := by
  obtain ⟨_, he⟩ := routePointsWithLanes_mem h hrt
  exact laneRouteOf_reversed_onPolyline_target_trunk hs he
end Layered
end Elegant
