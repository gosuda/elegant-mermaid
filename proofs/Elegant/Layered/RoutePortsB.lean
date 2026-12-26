import Elegant.Layered.RoutePortsA

set_option autoImplicit false

namespace Elegant
namespace Layered
namespace RouteImpl

theorem pairsAll_flatten_of (P : Point → Point → Prop) (S E : Nat → Point)
    (R : Nat → Nat → Prop) (hR : ∀ i j, R i j → P (E i) (S j)) :
    ∀ (es : List Nat) (pcs : List (List Point)),
      Zipped (fun i pc => pc.head? = some (S i) ∧ pc.getLast? = some (E i) ∧ pairsAll P pc) es pcs →
      chainRel R es → pairsAll P pcs.flatten
  | [], pcs, hz, _ => by
    cases pcs with
    | nil => simp [pairsAll]
    | cons _ _ => exact hz.elim
  | [i], pcs, hz, _ => by
    cases pcs with
    | nil => exact hz.elim
    | cons pc pcs' =>
      cases pcs' with
      | nil => simpa using hz.1.2.2
      | cons _ _ => exact hz.2.elim
  | i :: j :: rest, pcs, hz, hc => by
    cases pcs with
    | nil => exact hz.elim
    | cons pc pcs' =>
      cases pcs' with
      | nil => exact hz.2.elim
      | cons pc2 pcs'' =>
        have ih := pairsAll_flatten_of P S E R hR (j :: rest) (pc2 :: pcs'') hz.2 hc.2
        have hhead : (pc2 :: pcs'').flatten.head? = some (S j) := by
          have := hz.2.1.1
          cases hpc2 : pc2 with
          | nil => rw [hpc2] at this; simp at this
          | cons q qs =>
            rw [hpc2] at this
            simp at this
            simp [this]
        show pairsAll P (pc ++ (pc2 :: pcs'').flatten)
        exact pairsAll_append_of P pc _ (E i) (S j) hz.1.2.1 hhead hz.1.2.2 (hR i j hc.1) ih
theorem foldl_cmax_ge (g : Nat → Int) (P : Nat → Bool) :
    ∀ (l : List Nat) (m : Int), m ≤ l.foldl (fun m i => if P i then max m (g i) else m) m
  | [], m => Int.le_refl m
  | a :: l, m => by
    simp only [List.foldl_cons]
    have h1 := foldl_cmax_ge g P l (if P a then max m (g a) else m)
    have h2 : m ≤ (if P a then max m (g a) else m) := by
      split <;> omega
    exact Int.le_trans h2 h1

theorem foldl_cmax_ge_mem (g : Nat → Int) (P : Nat → Bool) :
    ∀ (l : List Nat) (m : Int) (i : Nat), i ∈ l → P i = true →
      g i ≤ l.foldl (fun m i => if P i then max m (g i) else m) m
  | [], m, i, h, _ => by simp at h
  | a :: l, m, i, h, hp => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with hia | hil
    · have h1 := foldl_cmax_ge g P l (if P a then max m (g a) else m)
      have h2 : g i ≤ (if P a then max m (g a) else m) := by
        rw [hia]
        rw [hia] at hp
        simp only [hp, ↓reduceIte]
        omega
      exact Int.le_trans h2 h1
    · exact foldl_cmax_ge_mem g P l _ i hil hp

theorem exists_min_mem (lt : Nat → Nat → Prop) (hirr : ∀ i, ¬ lt i i)
    (htrans : ∀ i j k, lt i j → lt j k → lt i k) :
    ∀ (L : List Nat), L ≠ [] → ∃ m ∈ L, ∀ x ∈ L, ¬ lt x m
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun x hx => by
      have : x = a := by simpa using hx
      subst this
      exact hirr x⟩
  | a :: b :: L, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_min_mem lt hirr htrans (b :: L) (by simp)
    by_cases hlt : lt a m
    · refine ⟨a, by simp, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hirr x
      · intro hxa
        exact hmin x hx (htrans x a m hxa hlt)
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hlt
      · exact hmin x hx

theorem exists_ready {n : Nat} {arc : Nat → Nat → Bool} (lt : Nat → Nat → Prop)
    (hirr : ∀ i, ¬ lt i i) (htrans : ∀ i j k, lt i j → lt j k → lt i k)
    (harc : ∀ i j, arc i j = true → lt i j) (done : List Nat) {j0 : Nat} (hj0 : j0 < n)
    (hnd : j0 ∉ done) : ∃ j, j < n ∧ kahnReady n arc done j = true := by
  have hne : (List.range n).filter (fun j => !done.contains j) ≠ [] := by
    intro h
    have : j0 ∈ (List.range n).filter (fun j => !done.contains j) := by
      simp [List.mem_filter, List.mem_range, hj0, hnd]
    rw [h] at this
    simp at this
  obtain ⟨m, hm, hmin⟩ := exists_min_mem lt hirr htrans _ hne
  simp only [List.mem_filter, List.mem_range, Bool.not_eq_true'] at hm hmin
  have hmd : m ∉ done := fun h => by
    have h2 := List.contains_iff_mem.mpr h
    have h3 := hm.2
    rw [h2] at h3
    exact absurd h3 (by decide)
  refine ⟨m, hm.1, kahnReady_iff.mpr ⟨hmd, fun i hi hij => ?_⟩⟩
  refine Classical.byContradiction fun hnot => ?_
  exact hmin i ⟨hi, Bool.eq_false_iff.mpr (fun h => hnot (List.contains_iff_mem.mp h))⟩
    (harc i m hij)

structure KInv (n : Nat) (arc : Nat → Nat → Bool) (straight : Nat → Bool) (done : List Nat)
    (sl : Nat → Int) : Prop where
  nodup : done.Nodup
  lt_n : ∀ j ∈ done, j < n
  arcs : ∀ j ∈ done, ∀ i, i < n → arc i j = true → i ∈ done ∧ sl i + 1 ≤ sl j
  nonneg : ∀ j ∈ done, straight j = false → 0 ≤ sl j

theorem kinv_step {n : Nat} {arc : Nat → Nat → Bool} {straight : Nat → Bool}
    (harc : ∀ i j, arc i j = true → straight i = false ∧ straight j = false)
    {done : List Nat} {sl : Nat → Int} {v : Nat} (hI : KInv n arc straight done sl)
    (hr : kahnReady n arc done v = true) (hv : v < n) :
    KInv n arc straight (v :: done)
      (fun j => if j = v then kahnValue n arc straight sl v else sl j) := by
  obtain ⟨hvn, hpre⟩ := kahnReady_iff.mp hr
  have hne : ∀ k ∈ done, k ≠ v := fun k hk h => hvn (h ▸ hk)
  refine ⟨List.nodup_cons.mpr ⟨hvn, hI.nodup⟩, ?_, ?_, ?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with hj | hj
    · rw [hj]; exact hv
    · exact hI.lt_n j hj
  · intro j hj i hi hij
    by_cases hjv : j = v
    · have hij' : arc i v = true := by rw [← hjv]; exact hij
      have hid := hpre i hi hij'
      have hiv : i ≠ v := hne i hid
      have hs : straight v = false := (harc i v hij').2
      refine ⟨List.mem_cons_of_mem _ hid, ?_⟩
      have hval : sl i + 1 ≤ kahnValue n arc straight sl v := by
        unfold kahnValue
        rw [hs]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact foldl_cmax_ge_mem (fun i => sl i + 1) (fun i => arc i v) (List.range n) 0 i
          (List.mem_range.mpr hi) hij'
      simp [hjv, hiv, hval]
    · have hjd : j ∈ done := (List.mem_cons.mp hj).resolve_left hjv
      obtain ⟨hid, hle⟩ := hI.arcs j hjd i hi hij
      refine ⟨List.mem_cons_of_mem _ hid, ?_⟩
      have hiv := hne i hid
      simp only [hiv, hjv, ↓reduceIte]
      exact hle
  · intro j hj hsj
    by_cases hjv : j = v
    · have hs : straight v = false := by rw [← hjv]; exact hsj
      have h0 : 0 ≤ kahnValue n arc straight sl v := by
        unfold kahnValue
        rw [hs]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact foldl_cmax_ge (fun i => sl i + 1) (fun i => arc i v) (List.range n) 0
      simpa [hjv] using h0
    · have hjd : j ∈ done := (List.mem_cons.mp hj).resolve_left hjv
      simp only [hjv, ↓reduceIte]
      exact hI.nonneg j hjd hsj

theorem kinv_conclude {n : Nat} {arc : Nat → Nat → Bool} {straight : Nat → Bool}
    {done : List Nat} {sl : Nat → Int} (hI : KInv n arc straight done sl)
    (hall : ∀ j, j < n → j ∈ done) :
    (∀ j, j < n → ∀ i, i < n → arc i j = true → sl i + 1 ≤ sl j) ∧
      (∀ j, j < n → straight j = false → 0 ≤ sl j) :=
  ⟨fun j hj i hi h => (hI.arcs j (hall j hj) i hi h).2,
   fun j hj hs => hI.nonneg j (hall j hj) hs⟩

theorem kahn_spec {n : Nat} {arc : Nat → Nat → Bool} {decl : Nat → Nat}
    {straight : Nat → Bool} (lt : Nat → Nat → Prop) (hirr : ∀ i, ¬ lt i i)
    (htrans : ∀ i j k, lt i j → lt j k → lt i k) (harc_lt : ∀ i j, arc i j = true → lt i j)
    (harc : ∀ i j, arc i j = true → straight i = false ∧ straight j = false) :
    ∀ (fuel : Nat) (done : List Nat) (sl : Nat → Int), KInv n arc straight done sl →
      n ≤ done.length + fuel →
      (∀ j, j < n → ∀ i, i < n → arc i j = true →
        kahn n arc decl straight fuel done sl i + 1 ≤ kahn n arc decl straight fuel done sl j) ∧
      (∀ j, j < n → straight j = false →
        0 ≤ kahn n arc decl straight fuel done sl j)
  | 0, done, sl, hI, hlen => by
    have hall : ∀ j, j < n → j ∈ done := by
      intro j hj
      refine Classical.byContradiction fun hnot => ?_
      have hnd : (j :: done).Nodup := List.nodup_cons.mpr ⟨hnot, hI.nodup⟩
      have hsub : (j :: done) ⊆ List.range n := by
        intro k hk
        rcases List.mem_cons.mp hk with hk | hk
        · rw [hk]; exact List.mem_range.mpr hj
        · exact List.mem_range.mpr (hI.lt_n k hk)
      have := hnd.length_le_of_subset hsub
      simp at this
      omega
    simpa [kahn] using kinv_conclude hI hall
  | fuel + 1, done, sl, hI, hlen => by
    simp only [kahn]
    cases hp : kahnPick n arc decl done with
    | none =>
      have hall : ∀ j, j < n → j ∈ done := by
        intro j hj
        refine Classical.byContradiction fun hnot => ?_
        obtain ⟨k, hk, hrk⟩ := exists_ready lt hirr htrans harc_lt done hj hnot
        have := kahnPick_none hp k hk
        rw [hrk] at this
        exact absurd this (by decide)
      exact kinv_conclude hI hall
    | some v =>
      obtain ⟨hvn, hrv⟩ := kahnPick_some hp
      have hI' := kinv_step harc hI hrv hvn
      exact kahn_spec lt hirr htrans harc_lt harc fuel (v :: done) _ hI' (by
        simp only [List.length_cons]; omega)

theorem segStraight_false {a : RoutingSegment} :
    segStraight a = false ↔ a.sourceX ≠ a.targetX := by
  simp [segStraight]

theorem segClass_spec (a : RoutingSegment) :
    (a.sourceX < a.targetX ∧ segClass a = 1 ∧ segSide a = -a.sourceX) ∨
      (¬ a.sourceX < a.targetX ∧ segClass a = 0 ∧ segSide a = a.sourceX) := by
  by_cases h : a.sourceX < a.targetX
  · exact Or.inl ⟨h, by simp [segClass, h], by simp [segSide, h]⟩
  · exact Or.inr ⟨h, by simp [segClass, h], by simp [segSide, h]⟩

theorem slotPriority_source_before {segs : List RoutingSegment} {i j : Nat} {a b : RoutingSegment}
    (h : isolatedReturnSources segs = true) (hi : segs[i]? = some a) (hj : segs[j]? = some b)
    (ha : isReturnSource a = true ∧ a.sourceX < a.targetX)
    (hb : isReturnSource b = true ∧ b.sourceX < b.targetX)
    (hne : a.targetX ≠ b.targetX) :
    segBefore (slotPriority segs) i j ↔ a.targetX < b.targetX := by
  have hna : ¬ a.targetX < a.sourceX := by omega
  have hnb : ¬ b.targetX < b.sourceX := by omega
  simp only [segBefore, slotPriority, h, ↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_map, hi, hj, Option.map_some, Option.getD_some]
  simp [segClass, segSide, upColumn, downColumn, ha.1, hb.1, hna, hnb, hne]

theorem mem_slotOrder (segs : List RoutingSegment) {i : Nat} (hi : i < segs.length) :
    i ∈ slotOrder segs := by
  simp only [slotOrder, List.mem_reverse]
  exact (OrderImpl.kahnOrder_perm _ _ segs.length (List.range segs.length) (by simp)).mem_iff.mpr
    (List.mem_range.mpr hi)

theorem segArc_lt {segs : List RoutingSegment} {order : List Nat} {i j : Nat}
    (h : segArc segs order i j = true) : order.idxOf i < order.idxOf j := by
  simp only [segArc, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem segArc_straight {segs : List RoutingSegment} {order : List Nat} {i j : Nat}
    (h : segArc segs order i j = true) :
    segStraight (segs.getD i default) = false ∧ segStraight (segs.getD j default) = false := by
  simp only [segArc, segConflict, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1, h.1.1.2⟩

theorem segConflict_comm {a b : RoutingSegment} (h : segConflict a b = true) :
    segConflict b a = true := by
  simp only [segConflict, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨⟨h2, h1⟩, by omega⟩

theorem numberSlots_spec (segs : List RoutingSegment) :
    (∀ i j, i < segs.length → j < segs.length → segArc segs (slotOrder segs) i j = true →
      numberSlots segs i + 1 ≤ numberSlots segs j) ∧
    (∀ j, j < segs.length → segStraight (segs.getD j default) = false →
      0 ≤ numberSlots segs j) := by
  have key := kahn_spec (n := segs.length)
    (arc := segArc segs (slotOrder segs))
    (decl := fun j => (segs.getD j default).decl)
    (straight := fun j => segStraight (segs.getD j default))
    (fun i j => (slotOrder segs).idxOf i < (slotOrder segs).idxOf j)
    (fun _ h => Nat.lt_irrefl _ h)
    (fun _ _ _ h1 h2 => Nat.lt_trans h1 h2)
    (fun _ _ h => segArc_lt h)
    (fun _ _ h => segArc_straight h) segs.length [] (fun _ => -1)
    ⟨List.nodup_nil, fun j hj => by simp at hj, fun j hj => by simp at hj,
      fun j hj => by simp at hj⟩
    (by simp)
  exact ⟨fun i j hi hj h => key.1 j hj i hi h, key.2⟩

theorem mem_numberGap_segments {segs : List RoutingSegment} {s : RoutingSegment}
    (h : s ∈ (numberGap segs).segments) :
    ∃ i, i < segs.length ∧ s = { segs.getD i default with slot := numberSlots segs i } := by
  simp only [numberGap, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, hi, rfl⟩

theorem numberGap_slots_nonneg (segs : List RoutingSegment) : 0 ≤ (numberGap segs).slots :=
  foldl_cmax_ge (fun i => numberSlots segs i + 1)
    (fun i => !segStraight (segs.getD i default)) (List.range segs.length) 0

theorem numberGap_slots_ge {segs : List RoutingSegment} {i : Nat} (hi : i < segs.length)
    (hs : segStraight (segs.getD i default) = false) :
    numberSlots segs i + 1 ≤ (numberGap segs).slots :=
  foldl_cmax_ge_mem (fun i => numberSlots segs i + 1)
    (fun i => !segStraight (segs.getD i default)) (List.range segs.length) 0 i
    (List.mem_range.mpr hi) (by rw [hs]; rfl)

theorem numberGap_slot_bounds {segs : List RoutingSegment} {i : Nat}
    (hi : i < segs.length) (hs : segStraight (segs.getD i default) = false) :
    0 ≤ numberSlots segs i ∧ numberSlots segs i + 1 ≤ (numberGap segs).slots :=
  ⟨(numberSlots_spec segs).2 i hi hs, numberGap_slots_ge hi hs⟩

theorem numberGap_separates (segs : List RoutingSegment) {i j : Nat}
    (hi : i < segs.length) (hj : j < segs.length) (hne : i ≠ j)
    (hc : segConflict (segs.getD i default) (segs.getD j default) = true) :
    numberSlots segs i ≠ numberSlots segs j := by
  have hpos : (slotOrder segs).idxOf i ≠ (slotOrder segs).idxOf j := fun h =>
    hne (OrderImpl.idxOf_inj_of_mem (mem_slotOrder segs hi) (mem_slotOrder segs hj) h)
  rcases Nat.lt_or_gt_of_ne hpos with h | h
  · have harc : segArc segs (slotOrder segs) i j = true := by
      simp only [segArc, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hc, h⟩
    have := (numberSlots_spec segs).1 i j hi hj harc
    omega
  · have harc : segArc segs (slotOrder segs) j i = true := by
      simp only [segArc, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨segConflict_comm hc, h⟩
    have := (numberSlots_spec segs).1 j i hj hi harc
    omega


theorem layersOk_spec {p : Proper} {layers : List (List Nat)} (h : layersOk p layers = true) :
    p.rank.length = p.nodes.length ∧
    (∀ v, v < p.nodes.length → 0 ≤ nodeW p v ∧ 0 ≤ nodeH p v) ∧
    (∀ (k : Nat) (l : List Nat), layers[k]? = some l → ∀ v ∈ l,
      v < p.nodes.length ∧ rk p.rank v = (k : Int)) ∧
    (∀ v, v < p.nodes.length →
      ∃ l, layers[(rk p.rank v).toNat]? = some l ∧ v ∈ l ∧ 0 ≤ rk p.rank v) ∧
    (∀ i, i < p.edges.length → (edgeAt p i).tail < p.nodes.length ∧
      (edgeAt p i).head < p.nodes.length ∧
      rk p.rank (edgeAt p i).head = rk p.rank (edgeAt p i).tail + 1) := by
  unfold layersOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨hlen, hsz⟩, hlay⟩, _⟩, hcov⟩, hedge⟩ := h
  have hsz' : ∀ nd ∈ p.nodes,
      0 ≤ nd.node.w ∧ nd.node.w ≤ I32_MAX ∧ 0 ≤ nd.node.h ∧ nd.node.h ≤ I32_MAX := by
    simpa [sizesOk, List.all_eq_true] using hsz
  have hlay' : ∀ (k : Nat) (l : List Nat), layers[k]? = some l → ∀ v ∈ l,
      v < p.nodes.length ∧ rk p.rank v = (k : Int) := by
    intro k l hkl v hv
    have hk : k < layers.length := (List.getElem?_eq_some_iff.mp hkl).1
    have hg : layers.getD k [] = l := by simp [List.getD_eq_getElem?_getD, hkl]
    exact hlay k hk v (by rw [hg]; exact hv)
  refine ⟨hlen, ?_, hlay', ?_, ?_⟩
  · intro v hv
    have hm := hsz' (p.nodes[v]) (List.getElem_mem hv)
    have hn : p.nodes[v]? = some p.nodes[v] := List.getElem?_eq_getElem hv
    simp only [nodeW, nodeH, hn]
    exact ⟨hm.1, hm.2.2.1⟩
  · intro v hv
    obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp (hcov v hv)
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hl
    have := hlay' k l hk v hvl
    have hk' : (rk p.rank v).toNat = k := by omega
    exact ⟨l, by rw [hk']; exact hk, hvl, by omega⟩
  · intro i hi
    have hmem : edgeAt p i ∈ p.edges := by
      have : edgeAt p i = p.edges[i] := by
        simp [edgeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [this]
      exact List.getElem_mem hi
    exact hedge _ hmem

theorem mapOk_range_getD {f : Nat → Except LayoutError Int} {m : Nat} {ys : List Int}
    (h : mapOk f (List.range m) = .ok ys) :
    ys.length = m ∧ ∀ i, i < m → f i = .ok (ys.getD i 0) := by
  refine ⟨by simpa using mapOk_length f _ ys h, fun i hi => ?_⟩
  obtain ⟨b, hb, hf⟩ := mapOk_getElem f (List.range m) ys h i (by simpa using hi)
  have hb' : ys.getD i 0 = b := by simp [List.getD_eq_getElem?_getD, hb]
  rw [hb']
  simpa using hf

theorem route_spec {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (h : route p layers x = .ok r) :
    layersOk p layers = true ∧ x.length = p.nodes.length ∧
    r.sourceX.length = p.edges.length ∧ r.targetX.length = p.edges.length ∧
    (∀ i, i < p.edges.length → sourcePort p x i = .ok (r.sourceX.getD i 0) ∧
        targetPort p x i = .ok (r.targetX.getD i 0)) ∧
    r.gaps = (List.range (layers.length - 1)).map
      (fun g => numberGap (gapSegments p r.sourceRun r.targetX g)) ∧
    r.segment = (List.range p.edges.length).map
      (fun i => (gapKeys p (gapOf p i)).idxOf (segKey p i)) := by
  unfold route at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · next h2 =>
      split at h
      · simp at h
      · next sx hsx =>
        split at h
        · simp at h
        · next tx htx =>
          split at h
          · simp at h
          · next sr hsr =>
            simp only [Except.ok.injEq] at h
            subst h
            have hl : layersOk p layers = true := by
              refine Classical.byContradiction fun hc => ?_
              exact h2 (Or.inl (Or.inl (by simpa using hc)))
            have hx : x.length = p.nodes.length := by
              refine Classical.byContradiction fun hc => ?_
              exact h2 (Or.inl (Or.inr hc))
            obtain ⟨hsl, hs⟩ := mapOk_range_getD hsx
            obtain ⟨htl, ht⟩ := mapOk_range_getD htx
            exact ⟨hl, hx, hsl, htl, fun i hi => ⟨hs i hi, ht i hi⟩, rfl, rfl⟩

theorem route_labelsOk {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (h : route p layers x = .ok r) : labelsOk p = true := by
  unfold route at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · next hguard =>
      refine Classical.byContradiction fun hc => ?_
      exact hguard (Or.inr (by simpa using hc))

theorem route_dummy_label {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r) {v : Nat} {nd : ProperNode}
    (hn : p.nodes[v]? = some nd) (hd : nd.dummy = true) (hh : 0 < nodeH p v) :
    nd.label = true := by
  have hgood := route_labelsOk hr
  simp only [labelsOk, List.all_eq_true, decide_eq_true_eq] at hgood
  have hh' : 0 < nd.node.h := by simpa [nodeH, hn] using hh
  exact hgood nd (List.mem_of_getElem? hn) hd hh'

theorem runAt_eq {p : Proper} {x sx : List Int} {i : Nat} {a : Int}
    (h : runAt p x sx i = .ok a) : a = runCoord p x sx i := by
  unfold runAt at h
  split at h
  · simp at h
  · simp only [Except.ok.injEq] at h
    exact h.symm

theorem route_run_spec {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (h : route p layers x = .ok r) :
    r.sourceRun.length = p.edges.length ∧
    ∀ i, i < p.edges.length → r.sourceRun.getD i 0 = runCoord p x r.sourceX i := by
  unfold route at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · next sx hsx =>
        split at h
        · simp at h
        · next tx htx =>
          split at h
          · simp at h
          · next sr hsr =>
            simp only [Except.ok.injEq] at h
            subst h
            obtain ⟨hrl, hr⟩ := mapOk_range_getD hsr
            exact ⟨hrl, fun i hi => runAt_eq (hr i hi)⟩

theorem portAt_eq {p : Proper} {x : List Int} {v : Nat} {es : List Nat} {i : Nat} {a : Int}
    (h : portAt p x v es i = .ok a) : a = portCoord p x v es i := by
  unfold portAt at h
  split at h
  · simp at h
  · simp only [Except.ok.injEq] at h
    exact h.symm

private theorem defaultPort_bounds {left w : Int} {k j : Nat}
    (hw : 0 ≤ w) (hj : j < k) :
    left ≤ left + Int.fdiv (((j : Int) + 1) * w) ((k : Int) + 1) ∧
      left + Int.fdiv (((j : Int) + 1) * w) ((k : Int) + 1) ≤ left + w := by
  have h1 : 0 ≤ Int.fdiv (((j : Int) + 1) * w) ((k : Int) + 1) :=
    Int.fdiv_nonneg (Int.mul_nonneg (by omega) hw) (by omega)
  have h2 : Int.fdiv (((j : Int) + 1) * w) ((k : Int) + 1) ≤ w := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    apply Int.ediv_le_of_le_mul (by omega)
    have hmul : ((j : Int) + 1) * w ≤ ((k : Int) + 1) * w :=
      Int.mul_le_mul_of_nonneg_right (by omega) hw
    rw [Int.mul_comm w]
    exact hmul
  omega

theorem fanStep_bounds {left w sep prev : Int} {k j : Nat} {cand : Option Int}
    (hw : 0 ≤ w) (hj : j < k) :
    left ≤ fanStep left w sep k j prev cand ∧
      fanStep left w sep k j prev cand ≤ left + w := by
  cases cand with
  | none =>
    simp only [fanStep]
    exact defaultPort_bounds hw hj
  | some c =>
    by_cases hc : left + max 1 (Int.fdiv w 8) ≤ c ∧
        c ≤ left + w - max 1 (Int.fdiv w 8) ∧ (j = 0 ∨ sep ≤ c - prev) ∧
        (k ≤ j + 1 ∨ sep ≤
          left + Int.fdiv (((j : Int) + 2) * w) ((k : Int) + 1) - c)
    · have h1 : left + max 1 (Int.fdiv w 8) ≤ c := hc.1
      have h2 : c ≤ left + w - max 1 (Int.fdiv w 8) := hc.2.1
      have hinset : 1 ≤ max 1 (Int.fdiv w 8) := Int.le_max_left 1 _
      simp only [fanStep]
      rw [ite_eq_left hc]
      omega
    · simp only [fanStep, hc, ite_false]
      exact defaultPort_bounds hw hj

theorem fanStep_candidate {left w sep prev c : Int} {k j : Nat} {cand : Option Int}
    (h : fanStep left w sep k j prev cand = c)
    (hdeflt : c ≠ left + Int.fdiv (((j : Int) + 1) * w) ((k : Int) + 1)) :
    cand = some c ∧
    left + max 1 (Int.fdiv w 8) ≤ c ∧ c ≤ left + w - max 1 (Int.fdiv w 8) ∧
    (j = 0 ∨ sep ≤ c - prev) ∧
    (k ≤ j + 1 ∨ sep ≤
      left + Int.fdiv (((j : Int) + 2) * w) ((k : Int) + 1) - c) := by
  cases cand with
  | none =>
    simp only [fanStep] at h
    exact absurd h.symm hdeflt
  | some a =>
    by_cases ha : left + max 1 (Int.fdiv w 8) ≤ a ∧
        a ≤ left + w - max 1 (Int.fdiv w 8) ∧ (j = 0 ∨ sep ≤ a - prev) ∧
        (k ≤ j + 1 ∨ sep ≤
          left + Int.fdiv (((j : Int) + 2) * w) ((k : Int) + 1) - a)
    · simp only [fanStep] at h
      rw [ite_eq_left ha] at h
      subst h
      exact ⟨rfl, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2⟩
    · simp only [fanStep, ha, ite_false] at h
      exact absurd h.symm hdeflt

theorem fanPortFor_bounds {p : Proper} {x : List Int} {v : Nat} {es : List Nat}
    {left w sep : Int} {k u : Nat} {ns : List Nat} {j : Nat} {prev : Int}
    (hw : 0 ≤ w) (hjk : j + ns.length ≤ k) (hu : u ∈ ns) :
    left ≤ fanPortFor p x v es left w sep k u ns j prev ∧
      fanPortFor p x v es left w sep k u ns j prev ≤ left + w := by
  induction ns generalizing j prev with
  | nil => simp at hu
  | cons a as ih =>
    have hjk' : j + as.length + 1 ≤ k := by
      simpa [Nat.add_assoc] using hjk
    by_cases hau : a = u
    · subst hau
      simp only [fanPortFor, ite_true]
      exact fanStep_bounds hw (by omega)
    · have huas : u ∈ as := by
        rcases List.mem_cons.mp hu with h | h
        · exact absurd h.symm hau
        · exact h
      simp only [fanPortFor, hau, ite_false]
      exact ih (j := j + 1)
        (prev := fanStep left w sep k j prev (faceCandidate? p x v a es)) (by omega) huas

private theorem fanGetD_mem {α : Type} {l : List α} {i : Nat} {d : α}
    (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

private theorem nodup_eraseDups_aux {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Nodup := by
  have key : ∀ n : Nat, ∀ l : List α, l.length = n → l.eraseDups.Nodup := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l hl
      induction l with
      | nil => exact List.nodup_nil
      | cons a as =>
        rw [List.eraseDups_cons, List.nodup_cons]
        have hlen : (List.filter (fun b => !b == a) as).length < n := by
          have h1 := List.length_filter_le (fun b => !b == a) as
          have h2 : as.length + 1 = n := by
            have := hl; simp at this; omega
          omega
        refine ⟨?_, ih _ hlen _ rfl⟩
        intro hmem
        rw [List.mem_eraseDups, List.mem_filter] at hmem
        simp at hmem
  exact key l.length l rfl

private theorem portNeighbours_nodup (p : Proper) (x : List Int) (v : Nat) (es : List Nat) :
    (portNeighbours p x v es).Nodup := by
  unfold portNeighbours
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_eraseDups_aux _)

theorem fanPortFor_candidate {p : Proper} {x : List Int} {v : Nat} {es : List Nat}
    {left w sep : Int} {k u : Nat} {ns : List Nat} {j : Nat} {prev : Int}
    (hnd : ns.Nodup) (hu : u ∈ ns) :
    fanPortFor p x v es left w sep k u ns j prev =
        left + Int.fdiv ((((j + ns.idxOf u : Nat) : Int) + 1) * w) ((k : Int) + 1) ∨
      ∃ c pc, faceCandidate? p x v u es = some c ∧
        fanPortFor p x v es left w sep k u ns j prev = c ∧
        left + max 1 (Int.fdiv w 8) ≤ c ∧ c ≤ left + w - max 1 (Int.fdiv w 8) ∧
        ((j + ns.idxOf u = 0) ∨ sep ≤ c - pc) ∧
        (ns.idxOf u = 0 → pc = prev) ∧
        (ns.idxOf u ≠ 0 → pc = fanPortFor p x v es left w sep k
          (ns.getD (ns.idxOf u - 1) u) ns j prev) ∧
        (k ≤ (j + ns.idxOf u) + 1 ∨
          sep ≤ left + Int.fdiv ((((j + ns.idxOf u : Nat) : Int) + 2) * w) ((k : Int) + 1) - c) := by
  induction ns generalizing j prev with
  | nil => simp at hu
  | cons a as ih =>
    have hnd' := List.nodup_cons.mp hnd
    by_cases hau : a = u
    · subst hau
      have hstep : fanPortFor p x v es left w sep k a (a :: as) j prev =
          fanStep left w sep k j prev (faceCandidate? p x v a es) := by
        simp only [fanPortFor, ite_true]
      simp only [List.idxOf_cons_self, Nat.add_zero]
      by_cases hdef : fanStep left w sep k j prev (faceCandidate? p x v a es) =
          left + Int.fdiv (((j : Int) + 1) * w) ((k : Int) + 1)
      · exact Or.inl (by rw [hstep]; exact hdef)
      · obtain ⟨hcand, h1, h2, h3, h4⟩ := fanStep_candidate rfl hdef
        refine Or.inr ⟨fanStep left w sep k j prev (faceCandidate? p x v a es), prev,
          hcand, hstep, h1, h2, h3, ?_, ?_, h4⟩
        · intro _
          rfl
        · intro hne
          exact absurd rfl hne
    · have huas : u ∈ as := by
        rcases List.mem_cons.mp hu with h | h
        · exact absurd h.symm hau
        · exact h
      have hna : a ∉ as := hnd'.1
      have hndas : as.Nodup := hnd'.2
      have hpos : j + (a :: as).idxOf u = (j + 1) + as.idxOf u := by
        rw [DfsProof.idxOf_cons_ne hau]
        omega
      have hne : (a :: as).idxOf u ≠ 0 := by
        rw [DfsProof.idxOf_cons_ne hau]
        exact Nat.succ_ne_zero _
      rcases ih (j := j + 1)
          (prev := fanStep left w sep k j prev (faceCandidate? p x v a es)) hndas huas with
        hdef | ⟨c, pc, hcand, hres, h1, h2, hprev, htie0, htie1, hnext⟩
      · simp only [fanPortFor, hau, ite_false]
        rw [hpos]
        exact Or.inl hdef
      · refine Or.inr ⟨c, pc, hcand, ?_, h1, h2, ?_, ?_, ?_, ?_⟩
        · simp only [fanPortFor, hau, ite_false]
          exact hres
        · rw [hpos]
          exact hprev
        · intro hzero
          exact absurd hzero hne
        · intro _
          by_cases hidx0 : as.idxOf u = 0
          · rw [htie0 hidx0]
            have htarget : (a :: as).getD ((a :: as).idxOf u - 1) u = a := by
              simp [DfsProof.idxOf_cons_ne hau, hidx0]
            rw [htarget]
            simp only [fanPortFor, ite_true]
          · have hmem : as.getD (as.idxOf u - 1) u ∈ as :=
              fanGetD_mem (by
                have hlt := List.idxOf_lt_length_of_mem huas
                omega)
            have hane : a ≠ as.getD (as.idxOf u - 1) u := by
              intro heq
              rw [← heq] at hmem
              exact hna hmem
            have htarget : (a :: as).getD ((a :: as).idxOf u - 1) u =
                as.getD (as.idxOf u - 1) u := by
              obtain ⟨t, ht⟩ : ∃ t, as.idxOf u = t + 1 := ⟨as.idxOf u - 1, by omega⟩
              rw [DfsProof.idxOf_cons_ne hau, ht, Nat.add_sub_cancel, Nat.add_sub_cancel,
                List.getD_cons_succ]
            rw [htarget, htie1 hidx0]
            simp only [fanPortFor, hane, ite_false]
        · rw [hpos]
          exact hnext

theorem portCoord_aligns_sole_label {p : Proper} {x : List Int} {v u : Nat} {es : List Nat}
    (hns : portNeighbours p x v es = [u])
    (hv : (p.nodes[v]?.map (·.label)).getD false = false)
    (hd : (p.nodes[v]?.map (·.dummy)).getD true = false)
    (hf : frameKind p v = 0)
    (hc : (p.nodes[v]?.map (·.node.centerPort)).getD false = false)
    (hh : 0 < nodeH p v) (hu : (p.nodes[u]?.map (·.label)).getD false = true)
    (hfit : leftOf p x v + max 1 (Int.fdiv (nodeW p v) 8) ≤ leftOf p x u ∧
      leftOf p x u ≤ leftOf p x v + nodeW p v - max 1 (Int.fdiv (nodeW p v) 8))
    (i : Nat) (us : List Nat) (j : Nat) :
    portCoord p x v es i = leftOf p x u ∧ portCoord p x u us j = leftOf p x u := by
  unfold leftOf at hfit
  simp [portCoord, hns, hv, soleLabelPort?, hu, hd, hf, hc, hh, leftOf, hfit.1, hfit.2]

private theorem otherEnd_mem_portNeighbours (p : Proper) (x : List Int) (v : Nat)
    {es : List Nat} {i : Nat} (hi : i ∈ es) :
    otherEnd (edgeAt p i) v ∈ portNeighbours p x v es := by
  unfold portNeighbours
  rw [List.mem_mergeSort, List.mem_eraseDups]
  exact List.mem_map.mpr ⟨i, hi, rfl⟩

theorem portCoord_centers_sole_neighbour {p : Proper} {x : List Int} {v u : Nat}
    {es : List Nat} {i : Nat} (hi : i ∈ es) (hns : portNeighbours p x v es = [u])
    (hv : (p.nodes[v]?.map (·.label)).getD false = false)
    (hc : (p.nodes[v]?.map (·.node.centerPort)).getD false = true) :
    portCoord p x v es i = xAt x v := by
  have hmem := otherEnd_mem_portNeighbours p x v hi
  rw [hns, List.mem_singleton] at hmem
  have hoff (left w : Int) : soleLabelPort? p x v [u] left w = none := by
    simp [soleLabelPort?, hc]
  have hfan : fanEligible p v [u] = false := by simp [fanEligible]
  simp only [portCoord, hv, Bool.false_eq_true, ↓reduceIte, hns, hoff, hfan, Bool.false_and, hmem, List.idxOf_cons_self]
  change xAt x v - Int.fdiv (nodeW p v) 2 + Int.fdiv (1 * nodeW p v) 2 = xAt x v
  rw [Int.one_mul]
  omega

theorem portCoord_paired_fallback {p : Proper} {x : List Int} {v i : Nat} {es : List Nat}
    (hv : (p.nodes[v]?.map (·.label)).getD false = false)
    (h : pairedRails p x v es (portNeighbours p x v es) = false) :
    let ns := portNeighbours p x v es
    let j := ns.idxOf (otherEnd (edgeAt p i) v)
    portCoord p x v es i = leftOf p x v +
      Int.fdiv (((j : Int) + 1) * nodeW p v) ((ns.length : Int) + 1) := by
  have noSingle (left w : Int) :
      soleLabelPort? p x v (portNeighbours p x v es) left w = none := by
    unfold soleLabelPort?
    split
    · next heq => rw [heq] at h; simp [pairedRails] at h
    · rfl
  simp only [portCoord, hv, Bool.false_eq_true, ↓reduceIte, noSingle, h, Bool.and_false, leftOf]

theorem portCoord_bounds {p : Proper} {x : List Int} {v : Nat} {es : List Nat} {i : Nat}
    (hi : i ∈ es) (hw : 0 ≤ nodeW p v) :
    xAt x v - Int.fdiv (nodeW p v) 2 ≤ portCoord p x v es i ∧
      portCoord p x v es i ≤ xAt x v - Int.fdiv (nodeW p v) 2 + nodeW p v := by
  have hj := List.idxOf_lt_length_of_mem (otherEnd_mem_portNeighbours p x v hi)
  unfold portCoord
  simp only
  split
  · omega
  split
  · next anchor ha =>
    unfold soleLabelPort? at ha
    split at ha <;> try contradiction
    split at ha <;> try contradiction
    dsimp only at ha
    split at ha <;> try contradiction
    simp only [Option.some.injEq] at ha
    have := Int.le_max_left 1 (Int.fdiv (nodeW p v) 8)
    omega
  split
  · next _hfan =>
    exact fanPortFor_bounds hw (by omega) (otherEnd_mem_portNeighbours p x v hi)
  exact defaultPort_bounds hw hj

theorem portCoord_fan_candidate_bounds {p : Proper} {x : List Int} {v : Nat}
    {es : List Nat} {i : Nat} (hi : i ∈ es)
    (hfan : fanEligible p v (portNeighbours p x v es) = true)
    (hlabel : (p.nodes[v]?.map (·.label)).getD false = false)
    (hsole : soleLabelPort? p x v (portNeighbours p x v es)
      (xAt x v - Int.fdiv (nodeW p v) 2) (nodeW p v) = none) :
    portCoord p x v es i =
        (xAt x v - Int.fdiv (nodeW p v) 2) +
          Int.fdiv (((((portNeighbours p x v es).idxOf (otherEnd (edgeAt p i) v) : Nat) : Int) + 1) *
            nodeW p v) (((portNeighbours p x v es).length : Int) + 1) ∨
      ∃ c pc, faceCandidate? p x v (otherEnd (edgeAt p i) v) es = some c ∧
        portCoord p x v es i = c ∧
        (xAt x v - Int.fdiv (nodeW p v) 2) + max 1 (Int.fdiv (nodeW p v) 8) ≤ c ∧
        c ≤ (xAt x v - Int.fdiv (nodeW p v) 2) + nodeW p v - max 1 (Int.fdiv (nodeW p v) 8) ∧
        (((portNeighbours p x v es).idxOf (otherEnd (edgeAt p i) v) = 0) ∨
          fanSep p v ≤ c - pc) ∧
        ((portNeighbours p x v es).idxOf (otherEnd (edgeAt p i) v) ≠ 0 →
          ∃ iprev ∈ es, otherEnd (edgeAt p iprev) v =
              (portNeighbours p x v es).getD
                (((portNeighbours p x v es).idxOf (otherEnd (edgeAt p i) v)) - 1)
                (otherEnd (edgeAt p i) v) ∧
            pc = portCoord p x v es iprev) ∧
        ((portNeighbours p x v es).length ≤
            (portNeighbours p x v es).idxOf (otherEnd (edgeAt p i) v) + 1 ∨
          fanSep p v ≤
            (xAt x v - Int.fdiv (nodeW p v) 2) +
              Int.fdiv (((((portNeighbours p x v es).idxOf (otherEnd (edgeAt p i) v) : Nat) : Int) + 2) *
                nodeW p v) (((portNeighbours p x v es).length : Int) + 1) - c) := by
  unfold portCoord
  simp only [hlabel, Bool.false_eq_true, ↓reduceIte, hfan, Bool.true_and]
  rw [hsole]
  dsimp only
  split
  · next _hfan =>
    have hspec := fanPortFor_candidate (p := p) (x := x) (v := v) (es := es)
      (left := xAt x v - Int.fdiv (nodeW p v) 2) (w := nodeW p v) (sep := fanSep p v)
      (k := (portNeighbours p x v es).length) (u := otherEnd (edgeAt p i) v)
      (ns := portNeighbours p x v es) (j := 0)
      (prev := xAt x v - Int.fdiv (nodeW p v) 2)
      (portNeighbours_nodup p x v es) (otherEnd_mem_portNeighbours p x v hi)
    rcases hspec with hdef | ⟨c, pc, hcand, hres, h1, h2, hprev, -, htie1, hnext⟩
    · exact Or.inl (by simpa using hdef)
    · refine Or.inr ⟨c, pc, hcand, hres, h1, h2, ?_, ?_, ?_⟩
      · simpa using hprev
      · intro hidxne
        have hmem_u := otherEnd_mem_portNeighbours p x v hi
        have hlt := List.idxOf_lt_length_of_mem hmem_u
        have hmem_prev : (portNeighbours p x v es).getD
            (((portNeighbours p x v es).idxOf (otherEnd (edgeAt p i) v)) - 1)
            (otherEnd (edgeAt p i) v) ∈ portNeighbours p x v es :=
          fanGetD_mem (by omega)
        unfold portNeighbours at hmem_prev
        rw [List.mem_mergeSort, List.mem_eraseDups] at hmem_prev
        obtain ⟨iprev, hiprev, hip⟩ := List.mem_map.mp hmem_prev
        exact ⟨iprev, hiprev, hip, by rw [htie1 hidxne, hip]; rfl⟩
      · simpa using hnext
  · next hnot =>
    exact Or.inl rfl

theorem sourcePort_congr {p : Proper} {x : List Int} {i i' : Nat}
    (ht : (edgeAt p i).tail = (edgeAt p i').tail) (hh : (edgeAt p i).head = (edgeAt p i').head) :
    sourcePort p x i = sourcePort p x i' := by
  unfold sourcePort portAt portCoord otherEnd
  simp only [ht, hh]

theorem targetPort_congr {p : Proper} {x : List Int} {i i' : Nat}
    (ht : (edgeAt p i).tail = (edgeAt p i').tail) (hh : (edgeAt p i).head = (edgeAt p i').head) :
    targetPort p x i = targetPort p x i' := by
  unfold targetPort portAt portCoord otherEnd
  simp only [ht, hh]

theorem mem_outgoingOf {p : Proper} {i : Nat} (hi : i < p.edges.length) :
    i ∈ outgoingOf p (edgeAt p i).tail := by
  simp [outgoingOf, hi]

theorem mem_incomingOf {p : Proper} {i : Nat} (hi : i < p.edges.length) :
    i ∈ incomingOf p (edgeAt p i).head := by
  simp [incomingOf, hi]

theorem port_ranges {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (h : route p layers x = .ok r) {i : Nat} (hi : i < p.edges.length) :
    xAt x (edgeAt p i).tail - Int.fdiv (nodeW p (edgeAt p i).tail) 2 ≤ r.sourceX.getD i 0 ∧
      r.sourceX.getD i 0 ≤ xAt x (edgeAt p i).tail - Int.fdiv (nodeW p (edgeAt p i).tail) 2 +
        nodeW p (edgeAt p i).tail ∧
    xAt x (edgeAt p i).head - Int.fdiv (nodeW p (edgeAt p i).head) 2 ≤ r.targetX.getD i 0 ∧
      r.targetX.getD i 0 ≤ xAt x (edgeAt p i).head - Int.fdiv (nodeW p (edgeAt p i).head) 2 +
        nodeW p (edgeAt p i).head := by
  obtain ⟨hl, _, _, _, hp, _⟩ := route_spec h
  obtain ⟨_, hsz, _, _, hedge⟩ := layersOk_spec hl
  obtain ⟨h1, h2, _⟩ := hedge i hi
  have hs := portAt_eq (hp i hi).1
  have ht := portAt_eq (hp i hi).2
  have b1 := portCoord_bounds (x := x) (mem_outgoingOf hi) (hsz _ h1).1
  have b2 := portCoord_bounds (x := x) (mem_incomingOf hi) (hsz _ h2).1
  rw [hs]
  rw [ht]
  exact ⟨b1.1, b1.2, b2.1, b2.2⟩

theorem getD_map_range {α : Type} (f : Nat → α) (n i : Nat) (hi : i < n) (d : α) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

def KeyConst (p : Proper) (f : List Int) : Prop :=
  ∀ i a, i < p.edges.length → a < p.edges.length →
    (edgeAt p a).tail = (edgeAt p i).tail → (edgeAt p a).head = (edgeAt p i).head →
      f.getD a 0 = f.getD i 0

theorem buildSegment_ports {p : Proper} {sx tx : List Int}
    (hs : KeyConst p sx) (ht : KeyConst p tx)
    {i : Nat} (hi : i < p.edges.length) :
    (buildSegment p sx tx (gapOf p i) (segKey p i)).sourceX = sx.getD i 0 ∧
    (buildSegment p sx tx (gapOf p i) (segKey p i)).targetX = tx.getD i 0 := by
  have hes : i ∈ (gapEdges p (gapOf p i)).filter (fun i' => segKey p i' == segKey p i) := by
    simp [gapEdges, hi]
  unfold buildSegment
  simp only
  generalize hE : (gapEdges p (gapOf p i)).filter (fun i' => segKey p i' == segKey p i) = es
    at hes ⊢
  cases es with
  | nil => simp at hes
  | cons a es' =>
    have ha : a ∈ (gapEdges p (gapOf p i)).filter (fun i' => segKey p i' == segKey p i) := by
      rw [hE]; simp
    obtain ⟨hga, hka⟩ := List.mem_filter.mp ha
    have ham : a < p.edges.length := by
      simp only [gapEdges, List.mem_filter, List.mem_range] at hga
      exact hga.1
    have hk : segKey p a = segKey p i := by simpa using hka
    have hk1 : (edgeAt p a).tail = (edgeAt p i).tail := by
      have := congrArg Prod.fst hk
      simpa [segKey] using this
    have hk2 : (edgeAt p a).head = (edgeAt p i).head := by
      have := congrArg Prod.snd hk
      simpa [segKey] using this
    simp only [List.headD_cons]
    exact ⟨hs i a hi ham hk1 hk2, ht i a hi ham hk1 hk2⟩

theorem route_keyConst {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (h : route p layers x = .ok r) :
    KeyConst p r.sourceX ∧ KeyConst p r.targetX ∧ KeyConst p r.sourceRun := by
  obtain ⟨_, _, _, _, hp, _⟩ := route_spec h
  obtain ⟨_, hrun⟩ := route_run_spec h
  have hs : KeyConst p r.sourceX := by
    intro i a hi ha ht hh
    have e : sourcePort p x a = sourcePort p x i := sourcePort_congr ht hh
    rw [(hp a ha).1, (hp i hi).1] at e
    simpa only [Except.ok.injEq] using e
  have htg : KeyConst p r.targetX := by
    intro i a hi ha ht hh
    have e : targetPort p x a = targetPort p x i := targetPort_congr ht hh
    rw [(hp a ha).2, (hp i hi).2] at e
    simpa only [Except.ok.injEq] using e
  refine ⟨hs, htg, ?_⟩
  intro i a hi ha ht hh
  rw [hrun a ha, hrun i hi]
  unfold runCoord
  rw [ht]
  split
  · rfl
  · exact hs i a hi ha ht hh

theorem route_segment_facts {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (h : route p layers x = .ok r) {i : Nat} (hi : i < p.edges.length) :
    gapOf p i + 1 < layers.length ∧
    0 ≤ (r.gaps.getD (gapOf p i) default).slots ∧
    ((r.gaps.getD (gapOf p i) default).segments.getD (r.segment.getD i 0) default).sourceX =
      r.sourceRun.getD i 0 ∧
    ((r.gaps.getD (gapOf p i) default).segments.getD (r.segment.getD i 0) default).targetX =
      r.targetX.getD i 0 ∧
    (r.sourceRun.getD i 0 ≠ r.targetX.getD i 0 →
      0 ≤ ((r.gaps.getD (gapOf p i) default).segments.getD (r.segment.getD i 0) default).slot ∧
      ((r.gaps.getD (gapOf p i) default).segments.getD (r.segment.getD i 0) default).slot + 1 ≤
        (r.gaps.getD (gapOf p i) default).slots) := by
  obtain ⟨hl, _, _, _, hp, hgaps, hseg⟩ := route_spec h
  obtain ⟨_, _, _, hcov, hedge⟩ := layersOk_spec hl
  obtain ⟨ht1, hh1, hrk⟩ := hedge i hi
  obtain ⟨lt, hlt, _, hlt0⟩ := hcov _ ht1
  obtain ⟨lh, hlh, _, hlh0⟩ := hcov _ hh1
  have hg : gapOf p i + 1 < layers.length := by
    have : (rk p.rank (edgeAt p i).head).toNat < layers.length :=
      (List.getElem?_eq_some_iff.mp hlh).1
    have e : (rk p.rank (edgeAt p i).head).toNat = gapOf p i + 1 := by
      simp only [gapOf]; omega
    omega
  have hgap : r.gaps.getD (gapOf p i) default =
      numberGap (gapSegments p r.sourceRun r.targetX (gapOf p i)) := by
    rw [hgaps]
    exact getD_map_range _ _ _ (by omega) _
  have hsegi : r.segment.getD i 0 = (gapKeys p (gapOf p i)).idxOf (segKey p i) := by
    rw [hseg]
    exact getD_map_range _ _ _ hi _
  have hkey : segKey p i ∈ gapKeys p (gapOf p i) := by
    simp only [gapKeys, List.mem_eraseDups, List.mem_map]
    exact ⟨i, by simp [gapEdges, hi], rfl⟩
  have hk : (gapKeys p (gapOf p i)).idxOf (segKey p i) < (gapKeys p (gapOf p i)).length :=
    List.idxOf_lt_length_of_mem hkey
  have hsl : (gapSegments p r.sourceRun r.targetX (gapOf p i)).length =
      (gapKeys p (gapOf p i)).length := by
    simp [gapSegments]
  have hseg' : (gapSegments p r.sourceRun r.targetX (gapOf p i)).getD
      ((gapKeys p (gapOf p i)).idxOf (segKey p i)) default =
      buildSegment p r.sourceRun r.targetX (gapOf p i) (segKey p i) := by
    have := List.getElem_idxOf hk
    simp only [gapSegments, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk, this]
    rfl
  obtain ⟨_, hkt, hkr⟩ := route_keyConst h
  obtain ⟨hs, ht⟩ := buildSegment_ports hkr hkt hi
  rw [hgap, hsegi]
  generalize hidx : (gapKeys p (gapOf p i)).idxOf (segKey p i) = idx at hk hseg' ⊢
  generalize hsegs : gapSegments p r.sourceRun r.targetX (gapOf p i) = segs at hsl hseg' ⊢
  have hidxl : idx < segs.length := by rw [hsl]; exact hk
  have hG : (numberGap segs).segments.getD idx default =
      { segs.getD idx default with slot := numberSlots segs idx } := by
    simp only [numberGap]
    exact getD_map_range _ _ _ hidxl _
  have hstr : segStraight (segs.getD idx default) = false ↔
      r.sourceRun.getD i 0 ≠ r.targetX.getD i 0 := by
    rw [hseg', segStraight_false]
    simp only [hs, ht]
  rw [hG, hseg']
  refine ⟨hg, numberGap_slots_nonneg segs, hs, ht, fun hne => ?_⟩
  have hf := hstr.mpr hne
  exact ⟨(numberSlots_spec segs).2 idx hidxl hf, numberGap_slots_ge hidxl hf⟩

structure Geo where
  rk : Nat → Nat
  left : Nat → Int
  wid : Nat → Int
  yv : Nat → Int
  hv : Nat → Int
  bd : Nat → Int
  T : Nat → Int
  H : Nat → Int

def Geo.rect (G : Geo) (v : Nat) : Rect := ⟨G.left v, G.yv v, G.wid v, G.hv v⟩

structure Geo.Ok (G : Geo) (n K : Nat) : Prop where
  wid_nn : ∀ v, v < n → 0 ≤ G.wid v
  hv_nn : ∀ v, v < n → 0 ≤ G.hv v
  H_nn : ∀ k, k < K → 0 ≤ G.H k
  rk_lt : ∀ v, v < n → G.rk v < K
  band : ∀ v, v < n → G.T (G.rk v) ≤ G.yv v ∧ G.yv v + G.hv v ≤ G.T (G.rk v) + G.H (G.rk v)
  mono : ∀ k k', k < k' → k' < K → G.T k + G.H k ≤ G.T k'
  frame_flat : ∀ v, v < n → (G.bd v = -2 ∨ G.bd v = 2) → G.hv v = 0
  apart : ∀ u v, u < n → v < n → G.rk u = G.rk v → u ≠ v →
    G.bd u ≠ -2 → G.bd u ≠ 2 → G.bd v ≠ -2 → G.bd v ≠ 2 → (0 < G.hv u ∨ 0 < G.hv v) →
    G.left u + G.wid u ≤ G.left v ∨ G.left v + G.wid v ≤ G.left u
  top_at : ∀ t, t < n → G.bd t = -2 → G.yv t + G.hv t ≤ G.T (G.rk t)
  top_clear : ∀ t v, t < n → v < n → G.bd t = -2 → G.rk v = G.rk t → v ≠ t →
    G.bd v ≠ -2 → G.bd v ≠ 2 → 0 < G.hv v →
    G.left v + G.wid v ≤ G.left t ∨ G.left t ≤ G.left v
  bottom_clear : ∀ t v, t < n → v < n → G.bd t = 2 → G.rk v = G.rk t → v ≠ t →
    G.bd v ≠ -2 → G.bd v ≠ 2 → 0 < G.hv v →
    G.left t + G.wid t ≤ G.left v ∨ G.left v + G.wid v ≤ G.left t

theorem Geo.Ok.nonframe {G : Geo} {n K : Nat} (hG : G.Ok n K) {v : Nat} (hv : v < n)
    (hpos : 0 < G.hv v) : G.bd v ≠ -2 ∧ G.bd v ≠ 2 := by
  constructor <;> intro h <;> have := hG.frame_flat v hv (by omega) <;> omega

theorem Geo.Ok.range_apart {G : Geo} {n K : Nat} (hG : G.Ok n K) {u v : Nat} (hu : u < n)
    (hv : v < n) (hrk : G.rk u = G.rk v) (hne : u ≠ v) (hnt : G.bd u ≠ -2)
    (hpos : 0 < G.hv v) :
    G.left u + G.wid u ≤ G.left v ∨ G.left v + G.wid v ≤ G.left u := by
  have nf := hG.nonframe hv hpos
  by_cases hb : G.bd u = 2
  · exact hG.bottom_clear u v hu hv hb hrk.symm (Ne.symm hne) nf.1 nf.2 hpos
  · exact hG.apart u v hu hv hrk hne hnt hb nf.1 nf.2 (Or.inr hpos)

theorem Geo.Ok.top_y {G : Geo} {n K : Nat} (hG : G.Ok n K) {u v : Nat} (hu : u < n)
    (hv : v < n) (hb : G.bd u = -2) (hrk : G.rk u = G.rk v) :
    G.yv u + G.hv u ≤ G.yv v := by
  have h1 := hG.top_at u hu hb
  have h2 := (hG.band v hv).1
  rw [← hrk] at h2
  omega

theorem miss_left {P Q : Point} {R : Rect} (h : max P.x Q.x ≤ R.x) :
    Polyline.segMisses P Q R := Or.inl h

theorem miss_right {P Q : Point} {R : Rect} (h : R.x + R.w ≤ min P.x Q.x) :
    Polyline.segMisses P Q R := Or.inr (Or.inl h)

theorem miss_above {P Q : Point} {R : Rect} (h : max P.y Q.y ≤ R.y) :
    Polyline.segMisses P Q R := Or.inr (Or.inr (Or.inl h))

theorem miss_below {P Q : Point} {R : Rect} (h : R.y + R.h ≤ min P.y Q.y) :
    Polyline.segMisses P Q R := Or.inr (Or.inr (Or.inr (Or.inl h)))


end RouteImpl
end Layered
end Elegant
