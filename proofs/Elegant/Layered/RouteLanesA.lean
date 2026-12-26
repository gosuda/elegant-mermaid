import Elegant.Layered.RouteForward

set_option autoImplicit false

namespace Elegant
namespace Layered
namespace RouteImpl

local macro "geo_omega" : tactic => `(tactic| (dsimp only [Geo.rect]; omega))

def labelTopFree (height clearance : Int) (lines : List Int) (t : Int) : Bool :=
  lines.all fun l => decide (l < t - clearance ∨ t + height + clearance ≤ l)

private def sweepDown (height clearance u : Int) : List Int → Int
  | [] => u
  | y :: ys =>
    if u + height + clearance ≤ y then u
    else sweepDown height clearance (max u (y + clearance + 1)) ys

private def sweepUp (height clearance u : Int) : List Int → Int
  | [] => u
  | y :: ys =>
    if y < u - clearance then u
    else sweepUp height clearance (min u (y - height - clearance)) ys

def clearLabelTop (center height clearance : Int) (lines : List Int) : Int :=
  if labelTopFree height clearance lines center then center
  else
    let rows := lines.mergeSort (fun a b => decide (a ≤ b))
    let down := sweepDown height clearance center rows
    let up := sweepUp height clearance center rows.reverse
    if center - up ≤ down - center then up else down

def reversedLabelRect (slot : Int) (top heights : List Int) (r : Routing)
    (runs : List ReversedLane) (run : ReversedLane) (width height : Int) : Rect :=
  { x := run.lane + slot
    y := clearLabelTop (Int.fdiv (reverseRunMid slot top heights r run.sourceGap run.sourceSegment +
      reverseRunMid slot top heights r run.targetGap run.targetSegment) 2 - Int.fdiv height 2)
      height (Int.fdiv slot 2)
      (laneCrossings slot top heights r runs (run.lane + slot) (run.lane + slot + width))
    w := width, h := height }

private theorem sweepDown_spec (h c : Int) :
    ∀ (ys : List Int), ys.Pairwise (· ≤ ·) → ∀ (u : Int),
      let d := sweepDown h c u ys
      u ≤ d ∧ labelTopFree h c ys d = true ∧
        ∀ v, u ≤ v → labelTopFree h c ys v = true → d ≤ v
  | [], _, u => by simp [sweepDown, labelTopFree]
  | y :: ys, sorted, u => by
    obtain ⟨hy, hs⟩ := List.pairwise_cons.mp sorted
    rw [sweepDown]
    split
    · rename_i stop
      refine ⟨Int.le_refl _, ?_, fun _ hv _ => hv⟩
      simp only [labelTopFree, List.all_eq_true, decide_eq_true_eq]
      intro z hz
      right
      rcases List.mem_cons.mp hz with rfl | hz
      · exact stop
      · exact Int.le_trans stop (hy z hz)
    · obtain ⟨hd, free, least⟩ := sweepDown_spec h c ys hs (max u (y + c + 1))
      have past := Int.le_trans (Int.le_max_right _ _) hd
      simp only [labelTopFree, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at free least ⊢
      refine ⟨Int.le_trans (Int.le_max_left _ _) hd, ⟨Or.inl (by omega), free⟩, ?_⟩
      rintro v hv ⟨clear, rest⟩
      exact least v (Int.max_le.mpr ⟨hv, by omega⟩) rest

private theorem sweepUp_spec (h c : Int) :
    ∀ (ys : List Int), ys.Pairwise (fun a b => b ≤ a) → ∀ (u : Int),
      let t := sweepUp h c u ys
      t ≤ u ∧ labelTopFree h c ys t = true ∧
        ∀ v, v ≤ u → labelTopFree h c ys v = true → v ≤ t
  | [], _, u => by simp [sweepUp, labelTopFree]
  | y :: ys, sorted, u => by
    obtain ⟨hy, hs⟩ := List.pairwise_cons.mp sorted
    rw [sweepUp]
    split
    · rename_i stop
      refine ⟨Int.le_refl _, ?_, fun _ hv _ => hv⟩
      simp only [labelTopFree, List.all_eq_true, decide_eq_true_eq]
      intro z hz
      left
      rcases List.mem_cons.mp hz with rfl | hz
      · exact stop
      · exact Int.lt_of_le_of_lt (hy z hz) stop
    · obtain ⟨ht, free, greatest⟩ := sweepUp_spec h c ys hs (min u (y - h - c))
      have past := Int.le_trans ht (Int.min_le_right _ _)
      simp only [labelTopFree, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at free greatest ⊢
      refine ⟨Int.le_trans ht (Int.min_le_left _ _), ⟨Or.inr (by omega), free⟩, ?_⟩
      rintro v hv ⟨clear, rest⟩
      exact greatest v (Int.le_min.mpr ⟨hv, by omega⟩) rest

theorem clearLabelTop_nearest (center height clearance : Int) (lines : List Int) :
    let t := clearLabelTop center height clearance lines
    labelTopFree height clearance lines t = true ∧
      ∀ v, labelTopFree height clearance lines v = true →
        (t - center).natAbs < (v - center).natAbs ∨
          ((t - center).natAbs = (v - center).natAbs ∧ t ≤ v) := by
  dsimp only [clearLabelTop]
  split
  · rename_i free
    exact ⟨free, fun v _ => by omega⟩
  · have sorted : (lines.mergeSort (fun a b => decide (a ≤ b))).Pairwise (· ≤ ·) := by
      apply List.Pairwise.imp (fun {a b} h => of_decide_eq_true h)
      exact List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
        (fun a b c hab hbc => decide_eq_true (Int.le_trans (of_decide_eq_true hab)
          (of_decide_eq_true hbc)))
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) lines
    have down := sweepDown_spec height clearance _ sorted center
    have up := sweepUp_spec height clearance _ (List.pairwise_reverse.mpr sorted) center
    simp only [labelTopFree, List.all_eq_true, decide_eq_true_eq, List.mem_reverse,
      List.mem_mergeSort] at down up ⊢
    obtain ⟨hd, downFree, least⟩ := down
    obtain ⟨hu, upFree, greatest⟩ := up
    constructor
    · split <;> assumption
    · intro v hv
      rcases Int.le_total center v with h | h
      · have := least v h hv
        split <;> omega
      · have := greatest v h hv
        split <;> omega

theorem clearLabelTop_free (center height clearance : Int) (lines : List Int) :
    labelTopFree height clearance lines (clearLabelTop center height clearance lines) = true :=
  (clearLabelTop_nearest center height clearance lines).1

theorem reversedLabelRect_clear (slot : Int) (top heights : List Int) (r : Routing)
    (runs : List ReversedLane) (run : ReversedLane) (width height : Int) :
    labelTopFree height (Int.fdiv slot 2)
      (laneCrossings slot top heights r runs (run.lane + slot) (run.lane + slot + width))
      (reversedLabelRect slot top heights r runs run width height).y = true :=
  clearLabelTop_free _ _ _ _

def laneSegment (p : Proper) (o order : Nat) (px lane : Int) : RoutingSegment :=
  { tail := p.nodes.length + 2 * o + order, head := p.nodes.length + 2 * o + order
    decl := (edgeAt p ((edgesOf p o).headD 0)).decl
    slot := -1, sourceX := px, targetX := lane, edges := [], run := order }

def laneOriginals (p : Proper) (reversed : List Bool) : List Nat :=
  (List.range p.chains.length).filter fun o =>
    reversed.getD o false && !(edgesOf p o).isEmpty

def forwardGapSegments (p : Proper) (base : Routing) (reversed : List Bool) (gap : Nat) :
    List RoutingSegment :=
  ((gapSegments p base.sourceRun base.targetX gap).map fun s =>
    { s with
      edges := s.edges.filter fun i => !reversedEdge reversed p i
      decl := minDecl ((s.edges.filter fun i => !reversedEdge reversed p i).map fun i =>
        (edgeAt p i).decl) }).filter fun s =>
      !s.edges.isEmpty

def runGapCount (p : Proper) (originals : List Nat) (gap : Nat) : Nat :=
  originals.foldl (fun n o =>
    n + (if gapOf p ((edgesOf p o).getLast?.getD 0) = gap then 1 else 0) +
      (if gapOf p ((edgesOf p o).headD 0) = gap then 1 else 0)) 0

def unreservedLaneOffset (slot : Int) (widths : List Int) (preceding : List Nat) : Int :=
  preceding.foldl (fun acc o => acc + 2 * slot + max 0 (widths.getD o 0)) 0

def makeLane (slot : Int) (p : Proper) (base : Routing) (x : List Int)
    (reversed : List Bool) (widths : List Int) (o index : Nat) : ReversedLane :=
  let originals := laneOriginals p reversed
  let offset := unreservedLaneOffset slot widths (originals.take index)
  let es := edgesOf p o
  let first := es.headD 0
  let last := es.getLast?.getD 0
  let sg := gapOf p last
  let tg := gapOf p first
  { original := o
    lane := laneRight p x + slot + offset
    sourceGap := sg, targetGap := tg
    sourceSegment := (forwardGapSegments p base reversed sg).length +
      runGapCount p (originals.take index) sg
    targetSegment := (forwardGapSegments p base reversed tg).length +
      runGapCount p (originals.take index) tg + if sg = tg then 1 else 0
    sourceX := base.targetX.getD last 0, targetX := base.sourceX.getD first 0
    targetRun := base.sourceRun.getD first 0
    sourceNode := (edgeAt p last).head, targetNode := (edgeAt p first).tail }

def plannedLanes (slot : Int) (p : Proper) (base : Routing) (x : List Int)
    (reversed : List Bool) (widths : List Int) : List ReversedLane :=
  (laneOriginals p reversed).zipIdx.map fun q => makeLane slot p base x reversed widths q.1 q.2

def laneGapSegments (p : Proper) (base : Routing) (reversed : List Bool)
    (runs : List ReversedLane) (gap : Nat) : List RoutingSegment :=
  forwardGapSegments p base reversed gap ++ runs.flatMap fun run =>
    (if run.sourceGap = gap then [laneSegment p run.original 0 run.sourceX run.lane] else []) ++
    (if run.targetGap = gap then [laneSegment p run.original 1 run.targetRun run.lane] else [])

def columnCycle (segs : List RoutingSegment) (k : Nat) : Bool :=
  (List.range segs.length).any fun j =>
    j != k && slotAbove (segs.getD k default) (segs.getD j default) &&
      slotAbove (segs.getD j default) (segs.getD k default)

def columnFree (segs : List RoutingSegment) (c : Int) : Bool :=
  segs.all fun s => s.sourceX != c && s.targetX != c

def jogNeighbour (sources : List Int) (segs : List RoutingSegment) (k : Nat) (left : Bool) :
    Int :=
  (List.range segs.length).foldl (fun n i =>
    if !(segs.getD i default).edges.isEmpty &&
        (segs.getD i default).tail == (segs.getD k default).tail &&
        (left && decide (sources.getD i 0 < sources.getD k 0) &&
            (n == sources.getD k 0 || decide (n < sources.getD i 0)) ||
          !left && decide (sources.getD k 0 < sources.getD i 0) &&
            (n == sources.getD k 0 || decide (sources.getD i 0 < n)))
    then sources.getD i 0 else n) (sources.getD k 0)

def jogAt (segs : List RoutingSegment) (own n : Int) : Option Int :=
  if Int.fdiv (own + n) 2 ≠ own ∧ Int.fdiv (own + n) 2 ≠ n ∧
       columnFree segs (Int.fdiv (own + n) 2) = true then
    some (Int.fdiv (own + n) 2)
  else none

def jogColumn (sources : List Int) (segs : List RoutingSegment) (k : Nat) : Option Int :=
  match jogAt segs (sources.getD k 0)
      (jogNeighbour sources segs k !(decide (sources.getD k 0 < (segs.getD k default).targetX))) with
  | some c => some c
  | none => jogAt segs (sources.getD k 0)
      (jogNeighbour sources segs k (decide (sources.getD k 0 < (segs.getD k default).targetX)))

def jogStep (sources : List Int) (segs : List RoutingSegment) (k : Nat) : List RoutingSegment :=
  if columnCycle segs k then
    match jogColumn sources segs k with
    | some c => segs.set k { segs.getD k default with sourceX := c }
    | none => segs
  else segs

def jogOrder (segs : List RoutingSegment) : List Nat :=
  ((List.range segs.length).filter fun k => !(segs.getD k default).edges.isEmpty).mergeSort
    fun a b => decide (segBefore segs b a)

def jogGap (segs : List RoutingSegment) : List RoutingSegment :=
  (jogOrder segs).foldl (jogStep (segs.map (·.sourceX))) segs

def segmentRun (segs : List RoutingSegment) (i : Nat) (run : Int) : Int :=
  match segs.findIdx? (fun s => s.edges.contains i) with
  | some j => (segs.getD j default).sourceX
  | none => run

def assembleLaneRouting (p : Proper) (base : Routing) (reversed : List Bool)
    (runs : List ReversedLane) : LaneRouting :=
  let raw := fun gap => jogGap (laneGapSegments p base reversed runs gap)
  { routing := { base with
      gaps := (List.range base.gaps.length).map fun gap => numberGap (raw gap)
      sourceRun := (List.range p.edges.length).map fun i =>
        segmentRun (raw (gapOf p i)) i (base.sourceRun.getD i 0)
      segment := (List.range p.edges.length).map fun i =>
        ((raw (gapOf p i)).findIdx? fun s => s.edges.contains i).getD 0 }
    runs := runs }

theorem jog_foldl {α β : Type} (P : α → Prop) (f : α → β → α) :
    ∀ (l : List β) (a : α), P a → (∀ b ∈ l, ∀ c, P c → P (f c b)) → P (l.foldl f a)
  | [], _, ha, _ => ha
  | b :: l, a, ha, hf =>
    jog_foldl P f l (f a b) (hf b (by simp) a ha) (fun b' hb' => hf b' (by simp [hb']))

theorem getD_mem_of_lt {l : List RoutingSegment} {m : Nat} (hm : m < l.length) :
    l.getD m default ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
  exact List.getElem_mem hm

theorem jogNeighbour_cases (sources : List Int) (segs : List RoutingSegment) (k : Nat)
    (left : Bool) :
    jogNeighbour sources segs k left = sources.getD k 0 ∨
      ∃ i, i < segs.length ∧ (segs.getD i default).edges ≠ [] ∧
        (segs.getD i default).tail = (segs.getD k default).tail ∧
        jogNeighbour sources segs k left = sources.getD i 0 := by
  unfold jogNeighbour
  refine jog_foldl (fun n => n = sources.getD k 0 ∨
      ∃ i, i < segs.length ∧ (segs.getD i default).edges ≠ [] ∧
        (segs.getD i default).tail = (segs.getD k default).tail ∧ n = sources.getD i 0)
    _ _ _ (Or.inl rfl) ?_
  intro i hi n hn
  split
  · next h =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      beq_iff_eq] at h
    exact Or.inr ⟨i, List.mem_range.mp hi, h.1.1, h.1.2, rfl⟩
  · exact hn

theorem jogAt_some {segs : List RoutingSegment} {own n c : Int} (h : jogAt segs own n = some c) :
    c = Int.fdiv (own + n) 2 ∧ c ≠ own ∧ c ≠ n := by
  unfold jogAt at h
  split at h
  · next hc =>
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, hc.1, hc.2.1⟩
  · cases h

theorem jogColumn_spec {sources : List Int} {segs : List RoutingSegment} {k : Nat} {c : Int}
    (h : jogColumn sources segs k = some c) :
    ∃ i, i < segs.length ∧ (segs.getD i default).edges ≠ [] ∧
      (segs.getD i default).tail = (segs.getD k default).tail ∧
      sources.getD i 0 ≠ sources.getD k 0 ∧
      c = Int.fdiv (sources.getD k 0 + sources.getD i 0) 2 := by
  have hside : ∃ left, c = Int.fdiv (sources.getD k 0 + jogNeighbour sources segs k left) 2 ∧
      c ≠ sources.getD k 0 := by
    unfold jogColumn at h
    split at h
    · next c' hc =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, (jogAt_some hc).1, (jogAt_some hc).2.1⟩
    · exact ⟨_, (jogAt_some h).1, (jogAt_some h).2.1⟩
  obtain ⟨left, hc, hown⟩ := hside
  rcases jogNeighbour_cases sources segs k left with he | ⟨i, hi, hed, ht, he⟩
  · rw [he, Int.fdiv_eq_ediv_of_nonneg _ (by decide)] at hc
    exact (hown (by omega)).elim
  · rw [he] at hc
    refine ⟨i, hi, hed, ht, fun heq => ?_, hc⟩
    rw [heq, Int.fdiv_eq_ediv_of_nonneg _ (by decide)] at hc
    exact hown (by omega)

def JogShape (segs cur : List RoutingSegment) : Prop :=
  cur.length = segs.length ∧ ∀ m, m < segs.length → ∃ c,
    cur.getD m default = { segs.getD m default with sourceX := c } ∧
    (c = (segs.getD m default).sourceX ∨
      ((segs.getD m default).edges ≠ [] ∧ ∃ i, i < segs.length ∧
        (segs.getD i default).edges ≠ [] ∧
        (segs.getD i default).tail = (segs.getD m default).tail ∧
        (segs.getD i default).sourceX ≠ (segs.getD m default).sourceX ∧
        c = Int.fdiv ((segs.getD m default).sourceX + (segs.getD i default).sourceX) 2))

theorem sources_getD {segs : List RoutingSegment} {m : Nat} (hm : m < segs.length) :
    (segs.map (·.sourceX)).getD m 0 = (segs.getD m default).sourceX := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]

theorem jogStep_shape {segs cur : List RoutingSegment} {k : Nat} (hk : k < segs.length)
    (hfw : (segs.getD k default).edges ≠ []) (h : JogShape segs cur) :
    JogShape segs (jogStep (segs.map (·.sourceX)) cur k) := by
  unfold jogStep
  split
  · split
    · next c hc =>
      obtain ⟨i, hi, hie, hit, hne, hcv⟩ := jogColumn_spec hc
      obtain ⟨hlen, hall⟩ := h
      have hi' : i < segs.length := by omega
      obtain ⟨ci, hci, _⟩ := hall i hi'
      obtain ⟨ck, hck, _⟩ := hall k hk
      simp only [hci, hck] at hie hit
      rw [sources_getD hi', sources_getD hk] at hne hcv
      refine ⟨by rw [List.length_set, hlen], fun m hm => ?_⟩
      have hkc : k < cur.length := by omega
      by_cases hkm : k = m
      · subst hkm
        refine ⟨c, ?_, Or.inr ⟨hfw, i, hi', hie, hit, hne, hcv⟩⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hkc, Option.getD_some, hck]
      · obtain ⟨cm, hcm, hprop⟩ := hall m hm
        refine ⟨cm, ?_, hprop⟩
        rw [← hcm, List.getD_eq_getElem?_getD, List.getElem?_set_ne hkm,
          ← List.getD_eq_getElem?_getD]
    · exact h
  · exact h

theorem mem_jogOrder {segs : List RoutingSegment} {k : Nat} (h : k ∈ jogOrder segs) :
    k < segs.length ∧ (segs.getD k default).edges ≠ [] := by
  unfold jogOrder at h
  rw [List.mem_mergeSort] at h
  simp only [List.mem_filter, List.mem_range, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at h
  exact h

theorem jogGap_shape (segs : List RoutingSegment) : JogShape segs (jogGap segs) := by
  unfold jogGap
  refine jog_foldl (JogShape segs) _ _ _
    ⟨rfl, fun m _ => ⟨(segs.getD m default).sourceX, rfl, Or.inl rfl⟩⟩ ?_
  intro k hk cur hcur
  obtain ⟨hkl, hfw⟩ := mem_jogOrder hk
  exact jogStep_shape hkl hfw hcur

theorem jogGap_length (segs : List RoutingSegment) : (jogGap segs).length = segs.length :=
  (jogGap_shape segs).1

theorem jogGap_getD {segs : List RoutingSegment} {m : Nat} (hm : m < segs.length) :
    ((jogGap segs).getD m default).edges = (segs.getD m default).edges ∧
    ((jogGap segs).getD m default).tail = (segs.getD m default).tail ∧
    ((jogGap segs).getD m default).targetX = (segs.getD m default).targetX ∧
    (((jogGap segs).getD m default).sourceX = (segs.getD m default).sourceX ∨
      ∃ i, i < segs.length ∧ (segs.getD i default).edges ≠ [] ∧
        (segs.getD i default).tail = (segs.getD m default).tail ∧
        (segs.getD i default).sourceX ≠ (segs.getD m default).sourceX ∧
        ((jogGap segs).getD m default).sourceX =
          Int.fdiv ((segs.getD m default).sourceX + (segs.getD i default).sourceX) 2) := by
  obtain ⟨c, hc, hcase⟩ := (jogGap_shape segs).2 m hm
  rw [hc]
  refine ⟨rfl, rfl, rfl, ?_⟩
  rcases hcase with h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr h

theorem jogGap_lane {segs : List RoutingSegment} {k : Nat} {s : RoutingSegment}
    (hk : segs[k]? = some s) (he : s.edges = []) : (jogGap segs)[k]? = some s := by
  have hlt : k < segs.length := (List.getElem?_eq_some_iff.mp hk).1
  have hd : segs.getD k default = s := by simp [List.getD_eq_getElem?_getD, hk]
  obtain ⟨c, hc, hcase⟩ := (jogGap_shape segs).2 k hlt
  rw [hd] at hc hcase
  have hcs : c = s.sourceX := by
    rcases hcase with h | ⟨hne, _⟩
    · exact h
    · exact absurd he hne
  have hl : k < (jogGap segs).length := by rw [jogGap_length]; exact hlt
  have hg : (jogGap segs)[k]? = some ((jogGap segs).getD k default) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  rw [hg, hc, hcs]

theorem lane_run_eq {p : Proper} {base : Routing} {reversed : List Bool}
    {runs : List ReversedLane} {i j : Nat} (hi : i < p.edges.length)
    (hf : (jogGap (laneGapSegments p base reversed runs (gapOf p i))).findIdx?
      (fun s => s.edges.contains i) = some j) :
    runOf (assembleLaneRouting p base reversed runs).routing i =
      ((jogGap (laneGapSegments p base reversed runs (gapOf p i))).getD j default).sourceX := by
  have h : (assembleLaneRouting p base reversed runs).routing.sourceRun.getD i 0 =
      segmentRun (jogGap (laneGapSegments p base reversed runs (gapOf p i))) i
        (base.sourceRun.getD i 0) :=
    getD_map_range _ _ _ hi _
  unfold runOf
  rw [h]
  simp only [segmentRun, hf]

def routeWithLanes (slot : Int) (p : Proper) (layers : List (List Nat)) (x : List Int)
    (reversed : List Bool) (labelWidths : List Int) : Except LayoutError LaneRouting :=
  if slot < 1 then .error .domain
  else match route p layers x with
  | .error e => .error e
  | .ok base =>
    let runs := plannedLanes slot p base x reversed labelWidths
    if runs.all (fun run => decide (I32_MIN ≤ run.lane ∧ run.lane ≤ I32_MAX)) then
      .ok (assembleLaneRouting p base reversed runs)
    else .error .overflow

theorem routeWithLanes_spec {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x : List Int} {reversed : List Bool} {widths : List Int} {lr : LaneRouting}
    (h : routeWithLanes slot p layers x reversed widths = .ok lr) :
    ∃ base, route p layers x = .ok base ∧ 1 ≤ slot ∧
      lr = assembleLaneRouting p base reversed (plannedLanes slot p base x reversed widths) := by
  unfold routeWithLanes at h
  split at h
  · simp at h
  · next hs =>
    split at h
    · simp at h
    · next base hb =>
      dsimp only at h
      split at h
      · simp only [Except.ok.injEq] at h
        exact ⟨base, hb, by omega, h.symm⟩
      · simp at h

theorem routeWithLanes_geometry {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x : List Int} {reversed : List Bool} {widths : List Int} {lr : LaneRouting}
    (h : routeWithLanes slot p layers x reversed widths = .ok lr) :
    layersOk p layers = true ∧ x.length = p.nodes.length ∧
      lr.routing.sourceX.length = p.edges.length ∧
      lr.routing.targetX.length = p.edges.length ∧
      lr.routing.gaps.length = layers.length - 1 ∧
      (∀ i, i < p.edges.length →
        sourcePort p x i = .ok (lr.routing.sourceX.getD i 0) ∧
        targetPort p x i = .ok (lr.routing.targetX.getD i 0)) ∧
      ∀ g ∈ lr.routing.gaps, ∃ segs, g = numberGap segs := by
  obtain ⟨base, hb, _, rfl⟩ := routeWithLanes_spec h
  obtain ⟨hl, hx, hs, ht, hp, hg, _⟩ := route_spec hb
  refine ⟨hl, hx, hs, ht, ?_, hp, ?_⟩
  · simp only [assembleLaneRouting, List.length_map, List.length_range]
    rw [hg]
    simp
  · intro g hm
    simp only [assembleLaneRouting, List.mem_map, List.mem_range] at hm
    obtain ⟨k, _, rfl⟩ := hm
    exact ⟨_, rfl⟩

theorem routeWithLanes_gap_nonneg {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x : List Int} {reversed : List Bool} {widths : List Int} {lr : LaneRouting}
    (h : routeWithLanes slot p layers x reversed widths = .ok lr) :
    ∀ k, k + 1 < layers.length → 0 ≤ (lr.routing.gaps.getD k default).slots := by
  obtain ⟨_, _, _, _, hlen, _, hg⟩ := routeWithLanes_geometry h
  intro k hk
  have hkl : k < lr.routing.gaps.length := by omega
  have heq : lr.routing.gaps.getD k default = lr.routing.gaps[k] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some]
  rw [heq]
  obtain ⟨segs, hs⟩ := hg _ (List.getElem_mem hkl)
  rw [hs]
  exact numberGap_slots_nonneg segs

theorem geo_ok_withLanes {slot gap : Int} {rankGap : Nat → Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {reversed : List Bool} {widths : List Int} {lr : LaneRouting}
    (h : routeWithLanes slot p layers x reversed widths = .ok lr)
    (hF : CoordFacts p layers x y top lr.routing gap rankGap slot) :
    (routeGeo p layers x y top).Ok p.nodes.length layers.length :=
  geo_ok_of_layers (routeWithLanes_geometry h).1 (routeWithLanes_gap_nonneg h) hF

theorem reverseRunMid_bounds {slot rankGap : Int} {top heights : List Int} {r : Routing}
    {gap index : Nat} (hslot : 1 ≤ slot) (hhalf : Int.fdiv slot 2 ≤ rankGap)
    (hsl : 0 ≤ ((r.gaps.getD gap default).segments.getD index default).slot)
    (hcount : ((r.gaps.getD gap default).segments.getD index default).slot + 1 ≤
      (r.gaps.getD gap default).slots)
    (hstep : top.getD gap 0 + heights.getD gap 0 + rankGap +
      slot * (r.gaps.getD gap default).slots ≤ top.getD (gap + 1) 0) :
    top.getD gap 0 + heights.getD gap 0 ≤ reverseRunMid slot top heights r gap index ∧
      reverseRunMid slot top heights r gap index ≤ top.getD (gap + 1) 0 := by
  have hhalf0 := Int.fdiv_nonneg (by omega : 0 ≤ slot) (by decide : 0 ≤ (2 : Int))
  have hmul0 := Int.mul_nonneg (by omega : 0 ≤ slot) (by omega :
    0 ≤ ((r.gaps.getD gap default).segments.getD index default).slot + 1)
  have hmul := Int.mul_le_mul_of_nonneg_left hcount (by omega : 0 ≤ slot)
  unfold reverseRunMid
  omega

theorem laneSlots_separate_overlapping_segments {slot : Int} {p : Proper}
    {layers : List (List Nat)} {x : List Int} {reversed : List Bool} {widths : List Int}
    {lr : LaneRouting} (h : routeWithLanes slot p layers x reversed widths = .ok lr) :
    ∀ g ∈ lr.routing.gaps, ∀ s ∈ g.segments, ∀ t ∈ g.segments,
      s ≠ t → segConflict s t = true → s.slot ≠ t.slot := by
  intro g hg s hs t ht hne hc
  obtain ⟨_, _, _, _, _, _, hgap⟩ := routeWithLanes_geometry h
  obtain ⟨segs, rfl⟩ := hgap g hg
  simp only [numberGap, List.mem_map, List.mem_range] at hs ht
  obtain ⟨i, hi, rfl⟩ := hs
  obtain ⟨j, hj, rfl⟩ := ht
  have hij : i ≠ j := by intro heq; subst heq; exact hne rfl
  exact numberGap_separates segs hi hj hij hc

theorem laneRight_bound (p : Proper) (x : List Int) {v : Nat} (hv : v < p.nodes.length) :
    xAt x v - Int.fdiv (nodeW p v) 2 + nodeW p v +
      (p.nodes.getD v default).node.loopExtent ≤ laneRight p x := by
  have h := foldl_cmax_ge_mem
    (fun v => xAt x v - Int.fdiv (nodeW p v) 2 + nodeW p v +
      (p.nodes.getD v default).node.loopExtent)
    (fun _ => true) (List.range p.nodes.length) 0 v (List.mem_range.mpr hv) rfl
  simpa only [laneRight, ite_true] using h

theorem plannedLanes_mem {slot : Int} {p : Proper} {base : Routing} {x : List Int}
    {reversed : List Bool} {widths : List Int} {run : ReversedLane}
    (h : run ∈ plannedLanes slot p base x reversed widths) :
    ∃ o index, (o, index) ∈ (laneOriginals p reversed).zipIdx ∧
      run = makeLane slot p base x reversed widths o index := by
  simp only [plannedLanes, List.mem_map] at h
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q.1, q.2, hq, rfl⟩

def reversedPoints (slot : Int) (p : Proper) (y top heights : List Int)
    (r : Routing) (run : ReversedLane) : List Point :=
  let cs := reverseRunMid slot top heights r run.sourceGap run.sourceSegment
  let ct := reverseRunMid slot top heights r run.targetGap run.targetSegment
  let targetY := tailPortY p y run.targetNode
  [⟨run.sourceX, yAt y run.sourceNode⟩, ⟨run.sourceX, cs⟩,
    ⟨run.lane, cs⟩, ⟨run.lane, ct⟩, ⟨run.targetRun, ct⟩,
    ⟨run.targetRun, targetY⟩, ⟨run.targetX, targetY⟩]

def laneRouteOf (slot : Int) (p : Proper) (y top heights : List Int)
    (r : LaneRouting) (o : Nat) : Except LayoutError EdgeRoute :=
  match r.runs.find? (fun run => run.original == o) with
  | none => routeOf p slot y top heights r.routing o
  | some run =>
    let points := reversedPoints slot p y top heights r.routing run
    if points.all (fun q => decide (I32_MIN ≤ q.x ∧ q.x ≤ I32_MAX ∧
        I32_MIN ≤ q.y ∧ q.y ≤ I32_MAX)) then .ok ⟨o, dedup points⟩
    else .error .overflow

def routePointsWithLanes (slot : Int) (p : Proper) (layers : List (List Nat))
    (x y top : List Int) (r : LaneRouting) : Except LayoutError (List EdgeRoute) :=
  if !layersOk p layers ∨ x.length ≠ p.nodes.length ∨ y.length ≠ p.nodes.length ∨
      top.length ≠ layers.length ∨ slot < 1 then .error .domain
  else mapOk (laneRouteOf slot p y top (layers.map (layerHeight p)) r)
    (List.range p.chains.length)

theorem laneRouteOf_original {slot : Int} {p : Proper} {y top heights : List Int}
    {r : LaneRouting} {o : Nat} {rt : EdgeRoute}
    (h : laneRouteOf slot p y top heights r o = .ok rt) : rt.original = o := by
  unfold laneRouteOf at h
  split at h
  · unfold routeOf at h
    split at h
    · simp at h
    · simp only [Except.ok.injEq] at h
      subst h; rfl
  · dsimp only at h
    split at h
    · simp only [Except.ok.injEq] at h
      subst h; rfl
    · simp at h

theorem routePointsWithLanes_mem {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {r : LaneRouting} {routes : List EdgeRoute}
    (h : routePointsWithLanes slot p layers x y top r = .ok routes)
    {rt : EdgeRoute} (hrt : rt ∈ routes) :
    rt.original < p.chains.length ∧
      laneRouteOf slot p y top (layers.map (layerHeight p)) r rt.original = .ok rt := by
  unfold routePointsWithLanes at h
  split at h
  · simp at h
  · obtain ⟨o, ho, he⟩ := mapOk_mem _ _ _ h rt hrt
    have hor := laneRouteOf_original he
    rw [hor]
    exact ⟨List.mem_range.mp ho, he⟩

theorem plannedLane_reversed {slot : Int} {p : Proper} {base : Routing} {x : List Int}
    {reversed : List Bool} {widths : List Int} {run : ReversedLane}
    (h : run ∈ plannedLanes slot p base x reversed widths) :
    reversed.getD run.original false = true := by
  obtain ⟨o, index, hq, rfl⟩ := plannedLanes_mem h
  have hm : o ∈ laneOriginals p reversed := by
    rw [← List.zipIdx_map_fst 0 (laneOriginals p reversed)]
    exact List.mem_map.mpr ⟨(o, index), hq, rfl⟩
  simp only [laneOriginals, List.mem_filter, Bool.and_eq_true] at hm
  exact hm.2.1

theorem plannedLane_exists {slot : Int} {p : Proper} {base : Routing} {x : List Int}
    {reversed : List Bool} {widths : List Int} {o : Nat}
    (ho : o < p.chains.length) (hr : reversed.getD o false = true)
    (hne : (edgesOf p o).isEmpty = false) :
    ∃ run ∈ plannedLanes slot p base x reversed widths, run.original = o := by
  have hm : o ∈ laneOriginals p reversed := by
    simp only [laneOriginals, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true']
    exact ⟨ho, hr, hne⟩
  rw [← List.zipIdx_map_fst 0 (laneOriginals p reversed)] at hm
  obtain ⟨q, hq, hqo⟩ := List.mem_map.mp hm
  refine ⟨makeLane slot p base x reversed widths q.1 q.2, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨q, hq, rfl⟩
  · exact hqo

theorem plannedLane_endpoints {slot : Int} {p : Proper} {base : Routing} {x : List Int}
    {reversed : List Bool} {widths : List Int} {run : ReversedLane} {i₀ i₁ : Nat}
    (hm : run ∈ plannedLanes slot p base x reversed widths)
    (h0 : (edgesOf p run.original).head? = some i₀)
    (h1 : (edgesOf p run.original).getLast? = some i₁) :
    run.sourceX = base.targetX.getD i₁ 0 ∧
      run.targetX = base.sourceX.getD i₀ 0 ∧
      run.sourceNode = (edgeAt p i₁).head ∧ run.targetNode = (edgeAt p i₀).tail ∧
      run.sourceGap = gapOf p i₁ ∧ run.targetGap = gapOf p i₀ ∧
      run.targetRun = base.sourceRun.getD i₀ 0 := by
  obtain ⟨o, index, _, rfl⟩ := plannedLanes_mem hm
  have hh : (edgesOf p o).headD 0 = i₀ := by
    cases he : edgesOf p o with
    | nil => simp [he, makeLane] at h0
    | cons a as =>
      simp only [makeLane, he, List.head?_cons, Option.some.injEq] at h0
      simpa [List.headD, he] using h0
  have hl : ((edgesOf p o).getLast?).getD 0 = i₁ := by
    have h1' : (edgesOf p o).getLast? = some i₁ := by simpa only [makeLane] using h1
    rw [h1']
    rfl
  simp only [makeLane, hh, hl]
  trivial


end RouteImpl
end Layered
end Elegant
