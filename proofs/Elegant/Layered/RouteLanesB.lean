import Elegant.Layered.RouteLanesA

set_option autoImplicit false

namespace Elegant
namespace Layered
namespace RouteImpl

local macro "geo_omega" : tactic => `(tactic| (dsimp only [Geo.rect]; omega))

theorem reversedPoints_orthogonal (slot : Int) (p : Proper) (y top heights : List Int)
    (r : Routing) (run : ReversedLane) :
    Polyline.isOrthogonal (reversedPoints slot p y top heights r run) = true := by
  simp [reversedPoints, Polyline.isOrthogonal, Polyline.isOrthogonal_cons]

theorem reversedPoints_endpoints (slot : Int) (p : Proper) (y top heights : List Int)
    (r : Routing) (run : ReversedLane) :
    (reversedPoints slot p y top heights r run).head? =
      some ⟨run.sourceX, yAt y run.sourceNode⟩ ∧
    (reversedPoints slot p y top heights r run).getLast? =
      some ⟨run.targetX, tailPortY p y run.targetNode⟩ := by
  simp [reversedPoints]

theorem gapLine_miss {G : Geo} {n K k v : Nat} (hG : G.Ok n K)
    (hk : k + 1 < K) (hv : v < n) {c ax bx : Int}
    (hc0 : G.T k + G.H k ≤ c) (hc1 : c ≤ G.T (k + 1)) :
    Polyline.segMisses ⟨ax, c⟩ ⟨bx, c⟩ (G.rect v) := by
  have bv := hG.band v hv
  have hKv := hG.rk_lt v hv
  by_cases h : G.rk v ≤ k
  · have bound : G.yv v + G.hv v ≤ G.T k + G.H k := by
      by_cases heq : G.rk v = k
      · simpa [heq] using bv.2
      · have hm := hG.mono (G.rk v) k (by omega) (by omega)
        have hh := hG.H_nn k (by omega)
        omega
    exact miss_below (by dsimp [Geo.rect]; omega)
  · have bound : G.T (k + 1) ≤ G.yv v := by
      by_cases heq : G.rk v = k + 1
      · simpa [heq] using bv.1
      · have hm := hG.mono (k + 1) (G.rk v) (by omega) hKv
        have hh := hG.H_nn (k + 1) hk
        omega
    exact miss_above (by dsimp [Geo.rect]; omega)

theorem upperStub_miss {G : Geo} {n K k u v : Nat} (hG : G.Ok n K)
    (hu : u < n) (hv : v < n) (hne : v ≠ u) (hpos : 0 < G.hv v) (hr : G.rk u = k + 1)
    {px c : Int} (hp : G.left u ≤ px ∧ px ≤ G.left u + G.wid u)
    (hc0 : G.T k + G.H k ≤ c) (hc1 : c ≤ G.T (k + 1)) :
    Polyline.segMisses ⟨px, G.yv u⟩ ⟨px, c⟩ (G.rect v) := by
  have bu := hG.band u hu
  have bv := hG.band v hv
  have hKu := hG.rk_lt u hu
  have hKv := hG.rk_lt v hv
  have hhu := hG.hv_nn u hu
  rw [hr] at bu hKu
  rcases Nat.lt_trichotomy (G.rk v) (k + 1) with h | h | h
  · have bound : G.yv v + G.hv v ≤ c := by
      by_cases heq : G.rk v = k
      · rw [heq] at bv; omega
      · have hm := hG.mono (G.rk v) k (by omega) (by omega)
        have hh := hG.H_nn k (by omega)
        omega
    exact miss_below (by dsimp [Geo.rect]; omega)
  · by_cases hbt : G.bd u = -2
    · apply miss_above
      have hty := hG.top_y hu hv hbt (by omega)
      rw [h] at bv
      geo_omega
    · exact range_miss (hG.range_apart hu hv (by omega) (Ne.symm hne) hbt hpos) hp hp
  · have hm := hG.mono (k + 1) (G.rk v) h hKv
    exact miss_above (by dsimp [Geo.rect]; omega)

theorem lowerStub_miss {G : Geo} {n K k u v : Nat} (hG : G.Ok n K)
    (hu : u < n) (hv : v < n) (hne : v ≠ u) (hpos : 0 < G.hv v) (hr : G.rk u = k)
    (hk : k + 1 < K) {px c : Int}
    (hx : (G.bd u ≠ -2 ∧ G.left u ≤ px ∧ px ≤ G.left u + G.wid u) ∨
      (G.bd u = -2 ∧ px = G.left u))
    (hc0 : G.T k + G.H k ≤ c) (hc1 : c ≤ G.T (k + 1)) :
    Polyline.segMisses ⟨px, c⟩ ⟨px, G.yv u + G.hv u⟩ (G.rect v) := by
  have bu := hG.band u hu
  have bv := hG.band v hv
  have hKu := hG.rk_lt u hu
  have hKv := hG.rk_lt v hv
  have hhu := hG.hv_nn u hu
  rw [hr] at bu hKu
  rcases Nat.lt_trichotomy (G.rk v) k with h | h | h
  · have hm := hG.mono (G.rk v) k h hKu
    have hh := hG.H_nn k hKu
    exact miss_below (by dsimp [Geo.rect]; omega)
  · rcases hx with ⟨hnt, hp⟩ | ⟨hbt, rfl⟩
    · exact range_miss (hG.range_apart hu hv (by omega) (Ne.symm hne) hnt hpos) hp hp
    · have nf := hG.nonframe hv hpos
      rcases hG.top_clear u v hu hv hbt (by omega) hne nf.1 nf.2 hpos with h' | h'
      · apply miss_right
        geo_omega
      · apply miss_left
        geo_omega
  · have bound : c ≤ G.yv v := by
      by_cases heq : G.rk v = k + 1
      · rw [heq] at bv; omega
      · have hm := hG.mono (k + 1) (G.rk v) (by omega) hKv
        have hh := hG.H_nn (k + 1) hk
        omega
    exact miss_above (by dsimp [Geo.rect]; omega)

theorem reversedSevenPoint_avoids {G : Geo} {n K source target v sg tg : Nat}
    (hG : G.Ok n K) (hs : source < n) (ht : target < n) (hv : v < n)
    (hvs : v ≠ source) (hvt : v ≠ target) (hpos : 0 < G.hv v)
    (hsr : G.rk source = sg + 1) (htr : G.rk target = tg)
    (htg : tg + 1 < K) {sx tx tr cs ct lane : Int}
    (hsx : G.left source ≤ sx ∧ sx ≤ G.left source + G.wid source)
    (htx : G.left target ≤ tx ∧ tx ≤ G.left target + G.wid target)
    (htrun : (G.bd target ≠ -2 ∧ tr = tx) ∨ (G.bd target = -2 ∧ tr = G.left target))
    (hcs0 : G.T sg + G.H sg ≤ cs) (hcs1 : cs ≤ G.T (sg + 1))
    (hct0 : G.T tg + G.H tg ≤ ct) (hct1 : ct ≤ G.T (tg + 1))
    (hlane : G.left v + G.wid v ≤ lane) :
    Polyline.allSegsMiss
      [⟨sx, G.yv source⟩, ⟨sx, cs⟩, ⟨lane, cs⟩, ⟨lane, ct⟩, ⟨tr, ct⟩,
        ⟨tr, G.yv target + G.hv target⟩, ⟨tx, G.yv target + G.hv target⟩] (G.rect v) := by
  have hw := hG.wid_nn target ht
  have htrr : G.left target ≤ tr ∧ tr ≤ G.left target + G.wid target := by
    rcases htrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact htx
    · omega
  have hxr : (G.bd target ≠ -2 ∧ G.left target ≤ tr ∧ tr ≤ G.left target + G.wid target) ∨
      (G.bd target = -2 ∧ tr = G.left target) := by
    rcases htrun with ⟨hnt, _⟩ | h
    · exact Or.inl ⟨hnt, htrr⟩
    · exact Or.inr h
  exact ⟨upperStub_miss hG hs hv hvs hpos hsr hsx hcs0 hcs1,
    gapLine_miss hG (by have := hG.rk_lt source hs; omega) hv hcs0 hcs1,
    miss_right (by dsimp [Geo.rect]; simpa using hlane),
    gapLine_miss hG htg hv hct0 hct1,
    lowerStub_miss hG ht hv hvt hpos htr htg hxr hct0 hct1,
    bottomEdge_hseg_miss hG ht hv hvt hpos htrr htx, trivial⟩

theorem laneRouteOf_forward_endpoints {slot : Int} {p : Proper} {y top heights : List Int}
    {r : LaneRouting} {o i₀ i₁ : Nat} {rt : EdgeRoute}
    (hn : r.runs.find? (fun run => run.original == o) = none)
    (h : laneRouteOf slot p y top heights r o = .ok rt)
    (h0 : (edgesOf p o).head? = some i₀) (h1 : (edgesOf p o).getLast? = some i₁) :
    rt.points.head? = some (pieceStart p y r.routing i₀) ∧
      rt.points.getLast? = some (pieceEnd p y r.routing i₁) := by
  simp only [laneRouteOf, hn] at h
  unfold routeOf at h
  split at h
  · simp at h
  · next pcs hp =>
      simp only [Except.ok.injEq] at h
      subst h
      have hz := mapOk_zipped _ _ _ hp
      have hz' : Zipped (fun i pc => pc.head? = some (pieceStart p y r.routing i) ∧
          pc.getLast? = some (pieceEnd p y r.routing i)) (edgesOf p o) pcs :=
        Zipped.imp _ _ (fun i _ pc hpc =>
          ⟨(pieceOf_basic hpc).1, (pieceOf_basic hpc).2.1⟩) hz
      exact ⟨by rw [dedup_head]; exact flatten_head _ pcs hz' i₀ h0,
        by rw [dedup_getLast]; exact flatten_last _ pcs hz' i₁ h1⟩

theorem laneRouteOf_reverse_endpoints {slot : Int} {p : Proper} {y top heights : List Int}
    {r : LaneRouting} {o : Nat} {run : ReversedLane} {rt : EdgeRoute}
    (hs : r.runs.find? (fun run => run.original == o) = some run)
    (h : laneRouteOf slot p y top heights r o = .ok rt) :
    rt.points.head? = some ⟨run.sourceX, yAt y run.sourceNode⟩ ∧
      rt.points.getLast? =
        some ⟨run.targetX, tailPortY p y run.targetNode⟩ := by
  simp only [laneRouteOf, hs] at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    rw [dedup_head, dedup_getLast]
    exact reversedPoints_endpoints _ _ _ _ _ _ _
  · simp at h

theorem laneSemantic_endpoints {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {reversed : List Bool} {widths : List Int} {lr : LaneRouting}
    {routes : List EdgeRoute}
    (hr : routeWithLanes slot p layers x reversed widths = .ok lr)
    (h : routePointsWithLanes slot p layers x y top lr = .ok routes) :
    ∀ rt ∈ routes, ∀ i₀ i₁, (edgesOf p rt.original).head? = some i₀ →
      (edgesOf p rt.original).getLast? = some i₁ →
      if reversed.getD rt.original false then
        rt.points.head? = some ⟨lr.routing.targetX.getD i₁ 0, yAt y (edgeAt p i₁).head⟩ ∧
        rt.points.getLast? = some ⟨lr.routing.sourceX.getD i₀ 0, tailPortY p y (edgeAt p i₀).tail⟩
      else
        rt.points.head? = some (pieceStart p y lr.routing i₀) ∧
        rt.points.getLast? = some (pieceEnd p y lr.routing i₁) := by
  intro rt hrt i₀ i₁ h0 h1
  obtain ⟨ho, he⟩ := routePointsWithLanes_mem h hrt
  obtain ⟨base, hb, _, hlr⟩ := routeWithLanes_spec hr
  have hruns : lr.runs = plannedLanes slot p base x reversed widths := by
    rw [hlr]; rfl
  cases hf : lr.runs.find? (fun run => run.original == rt.original) with
  | none =>
    have hn : reversed.getD rt.original false = false := by
      apply Classical.byContradiction
      intro hn
      have ht : reversed.getD rt.original false = true := by cases he : reversed.getD rt.original false <;> simp_all
      have hne : (edgesOf p rt.original).isEmpty = false := by
        cases he : edgesOf p rt.original <;> simp_all
      obtain ⟨run, hm, hor⟩ := plannedLane_exists (base := base) (x := x) (widths := widths) ho ht hne
      have hn := List.find?_eq_none.mp hf run (by rw [hruns]; exact hm)
      exact hn (by simp only [hor, beq_self_eq_true])
    simp only [hn, Bool.false_eq_true, ↓reduceIte]
    exact laneRouteOf_forward_endpoints hf he h0 h1
  | some run =>
    have hm : run ∈ plannedLanes slot p base x reversed widths := by
      rw [← hruns]; exact List.mem_of_find?_eq_some hf
    have hor : run.original = rt.original := by
      simpa only [beq_iff_eq] using List.find?_some hf
    have hrev := plannedLane_reversed hm
    rw [hor] at hrev
    simp only [hrev, ↓reduceIte]
    have hmends := plannedLane_endpoints hm (by rw [hor]; exact h0) (by rw [hor]; exact h1)
    have hends := laneRouteOf_reverse_endpoints hf he
    rcases hmends with ⟨hsx, htx, hsn, htn, _, _, _⟩
    rw [hsx, htx, hsn, htn] at hends
    have hs : lr.routing.sourceX = base.sourceX := by rw [hlr]; rfl
    have ht : lr.routing.targetX = base.targetX := by rw [hlr]; rfl
    simpa only [hs, ht] using hends

theorem laneRight_nonneg (p : Proper) (x : List Int) : 0 ≤ laneRight p x :=
  foldl_max_ge _ _ _

private theorem unreservedLaneOffset_nonneg {slot : Int} (widths : List Int)
    (xs : List Nat) (acc : Int) (hs : 0 ≤ slot) (hacc : 0 ≤ acc) :
    0 ≤ xs.foldl (fun a o => a + 2 * slot + max 0 (widths.getD o 0)) acc := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons o rest ih =>
    exact ih (acc + 2 * slot + max 0 (widths.getD o 0))
      (by
        have hw : 0 ≤ max 0 (widths.getD o 0) := Int.le_max_left 0 (widths.getD o 0)
        omega)

theorem plannedLane_right_strict {slot : Int} {p : Proper} {base : Routing} {x : List Int}
    {reversed : List Bool} {widths : List Int} {run : ReversedLane}
    (hs : 0 ≤ slot) (hm : run ∈ plannedLanes slot p base x reversed widths) :
    laneRight p x + slot ≤ run.lane := by
  obtain ⟨o, index, _, rfl⟩ := plannedLanes_mem hm
  have hoff : 0 ≤ unreservedLaneOffset slot widths ((laneOriginals p reversed).take index) :=
    unreservedLaneOffset_nonneg widths ((laneOriginals p reversed).take index) 0 hs (Int.le_refl 0)
  dsimp only [makeLane]
  omega

theorem plannedLane_right {slot : Int} {p : Proper} {base : Routing} {x : List Int}
    {reversed : List Bool} {widths : List Int} {run : ReversedLane}
    (hs : 0 ≤ slot) (hm : run ∈ plannedLanes slot p base x reversed widths) :
    laneRight p x ≤ run.lane := by
  have := plannedLane_right_strict hs hm
  omega


theorem laneRouteOf_reverse_avoids {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {lr : LaneRouting} {run : ReversedLane} {o : Nat} {rt : EdgeRoute}
    {v : Nat}
    (hf : lr.runs.find? (fun run => run.original == o) = some run)
    (he : laneRouteOf slot p y top (layers.map (layerHeight p)) lr o = .ok rt)
    (hG : (routeGeo p layers x y top).Ok p.nodes.length layers.length)
    (hs : run.sourceNode < p.nodes.length) (ht : run.targetNode < p.nodes.length)
    (hv : v < p.nodes.length) (hvs : v ≠ run.sourceNode) (hvt : v ≠ run.targetNode)
    (hsr : (rk p.rank run.sourceNode).toNat = run.sourceGap + 1)
    (htr : (rk p.rank run.targetNode).toNat = run.targetGap)
    (htg : run.targetGap + 1 < layers.length)
    (hsx : (boxRect p x y run.sourceNode).x ≤ run.sourceX ∧
      run.sourceX ≤ (boxRect p x y run.sourceNode).x + (boxRect p x y run.sourceNode).w)
    (htx : (boxRect p x y run.targetNode).x ≤ run.targetX ∧
      run.targetX ≤ (boxRect p x y run.targetNode).x + (boxRect p x y run.targetNode).w)
    (hcs : top.getD run.sourceGap 0 + (layers.map (layerHeight p)).getD run.sourceGap 0 ≤
        reverseRunMid slot top (layers.map (layerHeight p)) lr.routing run.sourceGap run.sourceSegment ∧
      reverseRunMid slot top (layers.map (layerHeight p)) lr.routing run.sourceGap run.sourceSegment ≤
        top.getD (run.sourceGap + 1) 0)
    (hct : top.getD run.targetGap 0 + (layers.map (layerHeight p)).getD run.targetGap 0 ≤
        reverseRunMid slot top (layers.map (layerHeight p)) lr.routing run.targetGap run.targetSegment ∧
      reverseRunMid slot top (layers.map (layerHeight p)) lr.routing run.targetGap run.targetSegment ≤
        top.getD (run.targetGap + 1) 0)
    (hvpos : 0 < nodeH p v)
    (htrun : (frameKind p run.targetNode ≠ -2 ∧ run.targetRun = run.targetX) ∨
      (frameKind p run.targetNode = -2 ∧
        run.targetRun = xAt x run.targetNode - Int.fdiv (nodeW p run.targetNode) 2))
    (hlane : (boxRect p x y v).x + (boxRect p x y v).w ≤ run.lane) :
    ¬ Polyline.hitsRect rt.points (boxRect p x y v) := by
  simp only [laneRouteOf, hf] at he
  split at he
  · simp only [Except.ok.injEq] at he
    subst he
    dsimp only
    apply Polyline.not_hits_of_allMiss
    rw [allSegsMiss_iff]
    apply pairsAll_dedup
    rw [← allSegsMiss_iff]
    change Polyline.allSegsMiss
      [⟨run.sourceX, yAt y run.sourceNode⟩,
        ⟨run.sourceX, reverseRunMid slot top (layers.map (layerHeight p)) lr.routing run.sourceGap run.sourceSegment⟩,
        ⟨run.lane, reverseRunMid slot top (layers.map (layerHeight p)) lr.routing run.sourceGap run.sourceSegment⟩,
        ⟨run.lane, reverseRunMid slot top (layers.map (layerHeight p)) lr.routing run.targetGap run.targetSegment⟩,
        ⟨run.targetRun, reverseRunMid slot top (layers.map (layerHeight p)) lr.routing run.targetGap run.targetSegment⟩,
        ⟨run.targetRun, tailPortY p y run.targetNode⟩,
        ⟨run.targetX, tailPortY p y run.targetNode⟩]
      ((routeGeo p layers x y top).rect v)
    have hy : tailPortY p y run.targetNode = yAt y run.targetNode + nodeH p run.targetNode := by
      by_cases htop : frameKind p run.targetNode = -2
      · have hflat : nodeH p run.targetNode = 0 :=
          hG.frame_flat run.targetNode ht (Or.inl htop)
        rw [tailPortY, ite_eq_left htop, hflat, Int.add_zero]
      · rw [tailPortY, ite_eq_right htop]
    rw [hy]
    exact reversedSevenPoint_avoids (G := routeGeo p layers x y top) hG hs ht hv hvs hvt hvpos
      hsr htr htg hsx htx htrun hcs.1 hcs.2 hct.1 hct.2
      (by simpa only [routeGeo, Geo.rect, boxRect, Int.min_self] using hlane)
  · simp at he

theorem laneSemantic_orthogonal {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {reversed : List Bool} {widths : List Int} {lr : LaneRouting}
    {routes : List EdgeRoute} (hP : ProperShape p)
    (hr : routeWithLanes slot p layers x reversed widths = .ok lr)
    (h : routePointsWithLanes slot p layers x y top lr = .ok routes) :
    ∀ rt ∈ routes, Polyline.isOrthogonal rt.points = true := by
  intro rt hrt
  obtain ⟨_, he⟩ := routePointsWithLanes_mem h hrt
  obtain ⟨base, hb, _, hlr⟩ := routeWithLanes_spec hr
  cases hf : lr.runs.find? (fun run => run.original == rt.original) with
  | some run =>
    simp only [laneRouteOf, hf] at he
    split at he
    · simp only [Except.ok.injEq] at he
      have hpts := congrArg EdgeRoute.points he
      rw [← hpts]
      dsimp only
      rw [isOrthogonal_iff]
      apply pairsAll_dedup
      rw [← isOrthogonal_iff]
      exact reversedPoints_orthogonal _ _ _ _ _ _ _
    · simp at he
  | none =>
    simp only [laneRouteOf, hf] at he
    unfold routeOf at he
    split at he
    · simp at he
    · next pcs hpcs =>
      simp only [Except.ok.injEq] at he
      have hpts := congrArg EdgeRoute.points he
      rw [← hpts]
      rw [isOrthogonal_iff]
      apply pairsAll_dedup
      refine pairsAll_flatten_of _ (pieceStart p y lr.routing) (pieceEnd p y lr.routing)
        (ChainLink p) ?_ (edgesOf p rt.original) pcs ?_ (hP rt.original)
      · intro i j hij
        have hc := chain_junction_orthogonal (y := y) hb hij
        have hs : lr.routing.sourceX = base.sourceX := by rw [hlr]; rfl
        have ht : lr.routing.targetX = base.targetX := by rw [hlr]; rfl
        simpa only [pieceStart, pieceEnd, hs, ht] using hc
      · exact Zipped.imp _ _ (fun i _ pc hpc => pieceOf_basic hpc)
          (mapOk_zipped _ _ _ hpcs)

theorem laneRun_node_facts {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x : List Int} {reversed : List Bool} {widths : List Int} {lr : LaneRouting}
    (hr : routeWithLanes slot p layers x reversed widths = .ok lr)
    {run : ReversedLane} (hm : run ∈ lr.runs) :
    run.sourceNode < p.nodes.length ∧ run.targetNode < p.nodes.length ∧
      (rk p.rank run.sourceNode).toNat = run.sourceGap + 1 ∧
      (rk p.rank run.targetNode).toNat = run.targetGap ∧
      run.targetGap + 1 < layers.length ∧
      xAt x run.sourceNode - Int.fdiv (nodeW p run.sourceNode) 2 ≤ run.sourceX ∧
      run.sourceX ≤ xAt x run.sourceNode - Int.fdiv (nodeW p run.sourceNode) 2 + nodeW p run.sourceNode ∧
      xAt x run.targetNode - Int.fdiv (nodeW p run.targetNode) 2 ≤ run.targetX ∧
      run.targetX ≤ xAt x run.targetNode - Int.fdiv (nodeW p run.targetNode) 2 + nodeW p run.targetNode ∧
      (xAt x run.targetNode - Int.fdiv (nodeW p run.targetNode) 2 ≤ run.targetRun ∧
        run.targetRun ≤ xAt x run.targetNode - Int.fdiv (nodeW p run.targetNode) 2 +
          nodeW p run.targetNode) ∧
      ((frameKind p run.targetNode ≠ -2 ∧ run.targetRun = run.targetX) ∨
        (frameKind p run.targetNode = -2 ∧
          run.targetRun = xAt x run.targetNode - Int.fdiv (nodeW p run.targetNode) 2)) := by
  obtain ⟨base, hb, _, hlr⟩ := routeWithLanes_spec hr
  have hmem : run ∈ plannedLanes slot p base x reversed widths := by
    rw [hlr] at hm; exact hm
  obtain ⟨o, index, hq, rfl⟩ := plannedLanes_mem hmem
  have hom : o ∈ laneOriginals p reversed := by
    rw [← List.zipIdx_map_fst 0 (laneOriginals p reversed)]
    exact List.mem_map.mpr ⟨(o, index), hq, rfl⟩
  have hne : (edgesOf p o).isEmpty = false := by
    simp only [laneOriginals, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hom
    exact hom.2.2
  have hfirst : (edgesOf p o).headD 0 ∈ edgesOf p o := by
    cases he : edgesOf p o with
    | nil => simp [he] at hne
    | cons a as => simp
  have hlast : (edgesOf p o).getLast?.getD 0 ∈ edgesOf p o := by
    cases he : (edgesOf p o).getLast? with
    | none => have := List.getLast?_eq_none_iff.mp he; simp [this] at hne
    | some a => simpa only [he, Option.getD_some] using List.mem_of_getLast? he
  have hi0 := mem_edgesOf hfirst
  have hi1 := mem_edgesOf hlast
  have hl := (route_spec hb).1
  have hedge := (layersOk_spec hl).2.2.2.2
  have h0 := hedge _ hi0
  have h1 := hedge _ hi1
  have hc := (layersOk_spec hl).2.2.2.1
  obtain ⟨l, hll, _, hn⟩ := hc _ h0.1
  obtain ⟨l', hll', _, hn'⟩ := hc _ h1.1
  have hgap := (route_segment_facts hb hi0).1
  have pr0 := port_ranges hb hi0
  have pr1 := port_ranges hb hi1
  dsimp only [makeLane]
  refine ⟨h1.2.1, h0.1, ?_, rfl, hgap, pr1.2.2.1, pr1.2.2.2, pr0.1, pr0.2.1,
    run_ranges hb hi0, run_cases hb hi0⟩
  unfold gapOf
  omega

theorem laneRun_right_bound {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y : List Int} {reversed : List Bool} {widths : List Int} {lr : LaneRouting}
    (hr : routeWithLanes slot p layers x reversed widths = .ok lr)
    {run : ReversedLane} (hm : run ∈ lr.runs) {v : Nat} (hv : v < p.nodes.length) :
    (boxRect p x y v).x + (boxRect p x y v).w ≤ run.lane := by
  have hext : (0 : Int) ≤ ((p.nodes.getD v default).node.loopExtent : Int) :=
    Int.natCast_nonneg _
  obtain ⟨base, hb, hs, hlr⟩ := routeWithLanes_spec hr
  have hmem : run ∈ plannedLanes slot p base x reversed widths := by
    rw [hlr] at hm; exact hm
  have hl := plannedLane_right (by omega : 0 ≤ slot) hmem
  have hbnd := laneRight_bound p x hv
  dsimp only [boxRect]
  omega

theorem laneRun_port_ne_lane {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x : List Int} {reversed : List Bool} {widths : List Int} {lr : LaneRouting}
    (hr : routeWithLanes slot p layers x reversed widths = .ok lr)
    {run : ReversedLane} (hm : run ∈ lr.runs) :
    run.sourceX ≠ run.lane ∧ run.targetRun ≠ run.lane := by
  have nf := laneRun_node_facts hr hm
  obtain ⟨base, hb, hs, hlr⟩ := routeWithLanes_spec hr
  have hmem : run ∈ plannedLanes slot p base x reversed widths := by
    rw [hlr] at hm; exact hm
  have hstrict := plannedLane_right_strict (by omega : 0 ≤ slot) hmem
  have hbs := laneRight_bound p x nf.1
  have hbt := laneRight_bound p x nf.2.1
  have hsn : (0 : Int) ≤ ((p.nodes.getD run.sourceNode default).node.loopExtent : Int) :=
    Int.natCast_nonneg _
  have htn : (0 : Int) ≤ ((p.nodes.getD run.targetNode default).node.loopExtent : Int) :=
    Int.natCast_nonneg _
  rcases nf with ⟨_, _, _, _, _, _, hsp, _, _, hrr, _⟩
  constructor <;> omega

theorem midOf_eq_reverseRunMid (p : Proper) (slot : Int) (top heights : List Int) (r : Routing) (i : Nat) :
    midOf p slot top heights r i = reverseRunMid slot top heights r (gapOf p i) (r.segment.getD i 0) :=
  rfl

theorem reverseRunMid_eq_of_segment {slot : Int} {top heights : List Int} {r : Routing}
    {gap segment : Nat} {s : RoutingSegment}
    (hs : s = (r.gaps.getD gap default).segments.getD segment default) :
    reverseRunMid slot top heights r gap segment =
      top.getD gap 0 + heights.getD gap 0 + slot * (s.slot + 1) + Int.fdiv slot 2 := by
  unfold reverseRunMid
  rw [← hs]

theorem slot_coordinate_ne_of_slot_ne {slot : Int} (hslot : 1 ≤ slot)
    {base : Int} {s_slot t_slot : Int} (hne : s_slot ≠ t_slot) :
    base + slot * (s_slot + 1) + Int.fdiv slot 2 ≠
    base + slot * (t_slot + 1) + Int.fdiv slot 2 := by
  intro heq
  have hmul : slot * (s_slot + 1) = slot * (t_slot + 1) := by omega
  have hpos : slot ≠ 0 := by omega
  have hnext := Int.eq_of_mul_eq_mul_left hpos hmul
  have : s_slot = t_slot := by omega
  exact hne this

theorem reverseRunMid_ne_of_slot_ne {slot : Int} {top heights : List Int} {r : Routing}
    {gap i j : Nat} (hslot : 1 ≤ slot)
    (hne : ((r.gaps.getD gap default).segments.getD i default).slot ≠
           ((r.gaps.getD gap default).segments.getD j default).slot) :
    reverseRunMid slot top heights r gap i ≠ reverseRunMid slot top heights r gap j := by
  unfold reverseRunMid
  apply slot_coordinate_ne_of_slot_ne hslot hne

theorem midOf_ne_of_slot_ne {p : Proper} {slot : Int} {top heights : List Int} {r : Routing}
    {i j : Nat} (hslot : 1 ≤ slot) (hgap : gapOf p i = gapOf p j)
    (hne : ((r.gaps.getD (gapOf p i) default).segments.getD (r.segment.getD i 0) default).slot ≠
           ((r.gaps.getD (gapOf p j) default).segments.getD (r.segment.getD j 0) default).slot) :
    midOf p slot top heights r i ≠ midOf p slot top heights r j := by
  rw [midOf_eq_reverseRunMid, midOf_eq_reverseRunMid, ← hgap]
  apply reverseRunMid_ne_of_slot_ne hslot
  intro heq
  apply hne
  rw [heq, hgap]

theorem laneTrunkCoordinates_separate {slot : Int} {top heights : List Int}
    {p : Proper} {layers : List (List Nat)} {x : List Int} {reversed : List Bool}
    {widths : List Int} {lr : LaneRouting}
    (hr : routeWithLanes slot p layers x reversed widths = .ok lr) :
    ∀ g ∈ lr.routing.gaps, ∀ s ∈ g.segments, ∀ t ∈ g.segments,
      s ≠ t → segConflict s t = true →
      ∀ (gap i j : Nat), lr.routing.gaps.getD gap default = g →
        g.segments.getD i default = s → g.segments.getD j default = t →
        reverseRunMid slot top heights lr.routing gap i ≠
        reverseRunMid slot top heights lr.routing gap j := by
  intro g hg s hs t ht hne hc gap i j hgap hsi htj
  have hslot_ne : s.slot ≠ t.slot :=
    laneSlots_separate_overlapping_segments hr g hg s hs t ht hne hc
  obtain ⟨_, _, hslot, _⟩ := routeWithLanes_spec hr
  have hne_slots : ((lr.routing.gaps.getD gap default).segments.getD i default).slot ≠
                   ((lr.routing.gaps.getD gap default).segments.getD j default).slot := by
    rw [hgap, hsi, htj]
    exact hslot_ne
  exact reverseRunMid_ne_of_slot_ne hslot hne_slots

theorem idxOf_eq_iff_eq_of_mem {α : Type} [DecidableEq α] {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) :
    l.idxOf a = l.idxOf b ↔ a = b := by
  constructor
  · intro h
    have hka := List.idxOf_lt_length_of_mem ha
    have hkb := List.idxOf_lt_length_of_mem hb
    have hea : l[l.idxOf a]? = some a := by
      rw [List.getElem?_eq_getElem hka, List.getElem_idxOf hka]
    have heb : l[l.idxOf b]? = some b := by
      rw [List.getElem?_eq_getElem hkb, List.getElem_idxOf hkb]
    have hopt : (some a : Option α) = some b := by
      rw [← hea, h, heb]
    exact Option.some.inj hopt
  · intro h
    rw [h]

theorem segKey_mem_gapKeys {p : Proper} {i : Nat} (hi : i < p.edges.length) :
    segKey p i ∈ gapKeys p (gapOf p i) := by
  simp only [gapKeys, List.mem_eraseDups, List.mem_map]
  exact ⟨i, by simp [gapEdges, hi], rfl⟩

theorem route_segment_getD {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r) {i : Nat} (hi : i < p.edges.length) :
    r.segment.getD i 0 = (gapKeys p (gapOf p i)).idxOf (segKey p i) := by
  obtain ⟨_, _, _, _, _, _, hseg⟩ := route_spec hr
  rw [hseg]
  exact getD_map_range (fun k => (gapKeys p (gapOf p k)).idxOf (segKey p k)) p.edges.length i hi 0

theorem route_segment_eq_iff_segKey_eq {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r)
    {i j : Nat} (hi : i < p.edges.length) (hj : j < p.edges.length)
    (hgap : gapOf p i = gapOf p j) :
    r.segment.getD i 0 = r.segment.getD j 0 ↔ segKey p i = segKey p j := by
  rw [route_segment_getD hr hi, route_segment_getD hr hj, hgap]
  have hki : segKey p i ∈ gapKeys p (gapOf p j) := by
    rw [← hgap]
    exact segKey_mem_gapKeys hi
  have hkj : segKey p j ∈ gapKeys p (gapOf p j) := segKey_mem_gapKeys hj
  exact idxOf_eq_iff_eq_of_mem hki hkj

theorem route_segment_lt_gap_segments_length {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r)
    {i : Nat} (hi : i < p.edges.length) (hg : gapOf p i + 1 < layers.length) :
    r.segment.getD i 0 < (r.gaps.getD (gapOf p i) default).segments.length := by
  obtain ⟨_, _, _, _, _, hgaps, _⟩ := route_spec hr
  rw [route_segment_getD hr hi]
  have hgap_eq : r.gaps.getD (gapOf p i) default =
      numberGap (gapSegments p r.sourceRun r.targetX (gapOf p i)) := by
    rw [hgaps]
    exact getD_map_range _ _ _ (by omega) _
  have hkey := segKey_mem_gapKeys hi
  have hk := List.idxOf_lt_length_of_mem hkey
  rw [hgap_eq]
  simp only [numberGap, gapSegments, List.length_map, List.length_range]
  exact hk

theorem route_segment_tail_head {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r)
    {i : Nat} (hi : i < p.edges.length) (hg : gapOf p i + 1 < layers.length) :
    ((r.gaps.getD (gapOf p i) default).segments.getD (r.segment.getD i 0) default).tail = (edgeAt p i).tail ∧
    ((r.gaps.getD (gapOf p i) default).segments.getD (r.segment.getD i 0) default).head = (edgeAt p i).head := by
  obtain ⟨_, _, _, _, _, hgaps, hseg⟩ := route_spec hr
  have hgap : r.gaps.getD (gapOf p i) default =
      numberGap (gapSegments p r.sourceRun r.targetX (gapOf p i)) := by
    rw [hgaps]
    exact getD_map_range _ _ _ (by omega) _
  have hsegi : r.segment.getD i 0 = (gapKeys p (gapOf p i)).idxOf (segKey p i) := by
    rw [hseg]
    exact getD_map_range _ _ _ hi _
  have hkey : segKey p i ∈ gapKeys p (gapOf p i) := segKey_mem_gapKeys hi
  have hk : (gapKeys p (gapOf p i)).idxOf (segKey p i) < (gapKeys p (gapOf p i)).length :=
    List.idxOf_lt_length_of_mem hkey
  have hsl : (gapSegments p r.sourceRun r.targetX (gapOf p i)).length =
      (gapKeys p (gapOf p i)).length := by
    simp [gapSegments]
  have hidxl : (gapKeys p (gapOf p i)).idxOf (segKey p i) < (gapSegments p r.sourceRun r.targetX (gapOf p i)).length := by
    rw [hsl]; exact hk
  have hG : (numberGap (gapSegments p r.sourceRun r.targetX (gapOf p i))).segments.getD ((gapKeys p (gapOf p i)).idxOf (segKey p i)) default =
      { (gapSegments p r.sourceRun r.targetX (gapOf p i)).getD ((gapKeys p (gapOf p i)).idxOf (segKey p i)) default with
        slot := numberSlots (gapSegments p r.sourceRun r.targetX (gapOf p i)) ((gapKeys p (gapOf p i)).idxOf (segKey p i)) } := by
    simp only [numberGap]
    exact getD_map_range _ _ _ hidxl _
  have hseg' : (gapSegments p r.sourceRun r.targetX (gapOf p i)).getD
      ((gapKeys p (gapOf p i)).idxOf (segKey p i)) default =
      buildSegment p r.sourceRun r.targetX (gapOf p i) (segKey p i) := by
    have := List.getElem_idxOf hk
    simp only [gapSegments, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk, this]
    rfl
  rw [hgap, hsegi, hG, hseg']
  unfold buildSegment
  simp only [segKey]
  exact ⟨trivial, trivial⟩

theorem segKey_ne_iff_tail_ne_or_head_ne (p : Proper) (i j : Nat) :
    segKey p i ≠ segKey p j ↔ (edgeAt p i).tail ≠ (edgeAt p j).tail ∨ (edgeAt p i).head ≠ (edgeAt p j).head := by
  constructor
  · intro h
    by_cases ht : (edgeAt p i).tail = (edgeAt p j).tail
    · by_cases hh : (edgeAt p i).head = (edgeAt p j).head
      · exfalso
        apply h
        show ((edgeAt p i).tail, (edgeAt p i).head) = ((edgeAt p j).tail, (edgeAt p j).head)
        rw [ht, hh]
      · exact Or.inr hh
    · exact Or.inl ht
  · intro h heq
    have h1 : (edgeAt p i).tail = (edgeAt p j).tail := congrArg Prod.fst heq
    have h2 : (edgeAt p i).head = (edgeAt p j).head := congrArg Prod.snd heq
    rcases h with ht | hh
    · exact ht h1
    · exact hh h2

theorem route_segments_tail_head_ne_iff_segKey_ne {p : Proper} {layers : List (List Nat)}
    {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r)
    {i j : Nat} (hi : i < p.edges.length) (hj : j < p.edges.length)
    (hgap : gapOf p i = gapOf p j) (hg : gapOf p i + 1 < layers.length) :
    (((r.gaps.getD (gapOf p i) default).segments.getD (r.segment.getD i 0) default).tail ≠
     ((r.gaps.getD (gapOf p j) default).segments.getD (r.segment.getD j 0) default).tail ∨
     ((r.gaps.getD (gapOf p i) default).segments.getD (r.segment.getD i 0) default).head ≠
     ((r.gaps.getD (gapOf p j) default).segments.getD (r.segment.getD j 0) default).head) ↔
    segKey p i ≠ segKey p j := by
  have hthi := route_segment_tail_head hr hi hg
  have hgj : gapOf p j + 1 < layers.length := by rwa [← hgap]
  have hthj := route_segment_tail_head hr hj hgj
  rw [hthi.1, hthi.2, hthj.1, hthj.2]
  exact (segKey_ne_iff_tail_ne_or_head_ne p i j).symm

theorem midOf_eq_of_segment_eq (p : Proper) (slot : Int) (top heights : List Int) (r : Routing)
    {i j : Nat} (hgap : gapOf p i = gapOf p j) (hseg : r.segment.getD i 0 = r.segment.getD j 0) :
    midOf p slot top heights r i = midOf p slot top heights r j := by
  unfold midOf
  rw [hgap, hseg]

theorem midOf_eq_of_segKey_eq {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r)
    (slot : Int) (top heights : List Int)
    {i j : Nat} (hi : i < p.edges.length) (hj : j < p.edges.length)
    (hgap : gapOf p i = gapOf p j) (hkey : segKey p i = segKey p j) :
    midOf p slot top heights r i = midOf p slot top heights r j := by
  have hseg : r.segment.getD i 0 = r.segment.getD j 0 :=
    (route_segment_eq_iff_segKey_eq hr hi hj hgap).mpr hkey
  exact midOf_eq_of_segment_eq p slot top heights r hgap hseg
end RouteImpl
end Layered
end Elegant
