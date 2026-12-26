import Elegant.Direct
import Elegant.DirectPaint
import Elegant.DirectStraighten
import Elegant.Layered.LaneEndsClauses

set_option autoImplicit false

namespace Elegant.Direct

open Layered.LaneBands

private def clear (s : Scene) (r : Route) : Bool :=
  Validator.routePortsOk s.layoutDump r && s.boxes.all (Validator.routeClear s.layoutDump r)

private def select (m : Model) (s : Scene) (r : Route) : Route :=
  match choose m s r with
  | none => r
  | some (a, b) =>
    let line := { r with points := [a, b] }
    if 2 ≤ r.points.length ∧ clear s line = true then line else r

private def replaceIfLegal (base : Scene) (r : Route) (candPts : List Point) : Route :=
  let cand := { r with points := candPts }
  if candPts.length ≤ r.points.length ∧
      (r.orthogonal = true → Polyline.isOrthogonal candPts = true) ∧
      clear base cand = true then cand
  else r

private def straightenWalk (m : Model) (base : Scene) :
    List Route → List Route → List Group → List Route × List Group
  | _, [], items => ([], items)
  | revPrefix, r :: suffix, items =>
    let curScene : Scene :=
      { base with routes := revPrefix.reverse ++ (r :: suffix), items := items }
    match DirectStraighten.straightenOne m curScene revPrefix.length r with
    | none =>
      let res := straightenWalk m base (r :: revPrefix) suffix items
      (r :: res.1, res.2)
    | some candPts =>
      let r' := replaceIfLegal base r candPts
      let items' := if r'.points == r.points then items
        else DirectStraighten.retargetEdgeGroups items r.id r.points r'.points
      let res := straightenWalk m base (r' :: revPrefix) suffix items'
      (r' :: res.1, res.2)

def finish (m : Model) (result : Layered.FamilyResult) : Layered.FamilyResult :=
  let s := result.scene
  let routes1 := s.routes.map (select m s)
  let items1 := paint m s routes1
  let (routes2, items2) :=
    if m.kind == "sequence" || m.kind == "gitgraph" || m.kind == "railroad" ||
        m.kind == "treeview" || m.kind == "timeline" then
      (routes1, items1)
    else
      straightenWalk m s [] routes1 items1
  { result with scene := { s with routes := routes2, items := items2 } }

private def relation (r : Route) := (r.id, r.fromId, r.toId, r.orthogonal)

private theorem select_relation (m : Model) (s : Scene) (r : Route) :
    relation (select m s r) = relation r ∧ (select m s r).points.length ≤ r.points.length := by
  unfold select
  split
  · exact ⟨rfl, Nat.le_refl _⟩
  · dsimp only
    split
    · next h => exact ⟨rfl, h.1⟩
    · exact ⟨rfl, Nat.le_refl _⟩

private theorem replaceIfLegal_relation (base : Scene) (r : Route) (candPts : List Point) :
    relation (replaceIfLegal base r candPts) = relation r ∧
      (replaceIfLegal base r candPts).points.length ≤ r.points.length := by
  unfold replaceIfLegal
  dsimp only
  split
  · next h => exact ⟨rfl, h.1⟩
  · exact ⟨rfl, Nat.le_refl _⟩

private theorem straightenWalk_relations (m : Model) (base : Scene) :
    ∀ (revPrefix suffix : List Route) (items : List Group),
      ((straightenWalk m base revPrefix suffix items).1).map relation = suffix.map relation
  | _, [], _ => rfl
  | revPrefix, r :: suffix, items => by
    unfold straightenWalk
    dsimp only
    cases DirectStraighten.straightenOne m
        { base with routes := revPrefix.reverse ++ (r :: suffix), items := items }
        revPrefix.length r with
    | none =>
      dsimp only [List.map_cons]
      rw [straightenWalk_relations m base (r :: revPrefix) suffix items]
    | some candPts =>
      dsimp only [List.map_cons]
      rw [(replaceIfLegal_relation base r candPts).1,
        straightenWalk_relations m base (replaceIfLegal base r candPts :: revPrefix) suffix _]

private theorem select_relations_eq (m : Model) (s : Scene) :
    (s.routes.map (select m s)).map relation = s.routes.map relation := by
  rw [List.map_map]
  exact List.map_congr_left fun r _ => (select_relation m s r).1

theorem finish_relations (m : Model) (result : Layered.FamilyResult) :
    (finish m result).scene.routes.map (fun r => (r.id, r.fromId, r.toId, r.orthogonal)) =
    result.scene.routes.map (fun r => (r.id, r.fromId, r.toId, r.orthogonal)) := by
  unfold finish
  dsimp only
  split
  · exact select_relations_eq m result.scene
  · change ((straightenWalk m result.scene [] (result.scene.routes.map (select m result.scene))
        (paint m result.scene (result.scene.routes.map (select m result.scene)))).1).map relation =
      result.scene.routes.map relation
    rw [straightenWalk_relations]
    exact select_relations_eq m result.scene

private theorem straightenWalk_points_le (m : Model) (base : Scene) :
    ∀ (revPrefix suffix : List Route) (items : List Group),
      (((straightenWalk m base revPrefix suffix items).1).map (·.points.length)).sum ≤
        (suffix.map (·.points.length)).sum
  | _, [], _ => Nat.le_refl _
  | revPrefix, r :: suffix, items => by
    unfold straightenWalk
    dsimp only
    cases DirectStraighten.straightenOne m
        { base with routes := revPrefix.reverse ++ (r :: suffix), items := items }
        revPrefix.length r with
    | none =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (Nat.le_refl _)
        (straightenWalk_points_le m base (r :: revPrefix) suffix items)
    | some candPts =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (replaceIfLegal_relation base r candPts).2
        (straightenWalk_points_le m base (replaceIfLegal base r candPts :: revPrefix) suffix _)

private theorem select_points_le (m : Model) (s : Scene) :
    ((s.routes.map (select m s)).map (·.points.length)).sum ≤
      (s.routes.map (·.points.length)).sum := by
  generalize s.routes = rs
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (select_relation m s r).2 ih

theorem finish_points_le (m : Model) (result : Layered.FamilyResult) :
    ((finish m result).scene.routes.map (·.points.length)).sum ≤
      (result.scene.routes.map (·.points.length)).sum := by
  unfold finish
  dsimp only
  split
  · exact select_points_le m result.scene
  · exact Nat.le_trans
      (straightenWalk_points_le m result.scene [] _ _)
      (select_points_le m result.scene)

private def legal (s : Scene) (r : Route) : Prop :=
  (r.orthogonal = true → Polyline.isOrthogonal r.points = true) ∧ clear s r = true

private theorem select_legal {s : Scene} {r : Route} (m : Model)
    (h : legal s r) : legal s (select m s r) := by
  unfold select
  cases hp : choose m s r with
  | none => exact h
  | some pair =>
    obtain ⟨a, b⟩ := pair
    dsimp only
    split
    · rename_i hc
      refine ⟨fun _ => ?_, hc.2⟩
      simpa only [Polyline.isOrthogonal, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
        using choose_axis hp
    · exact h

private theorem replaceIfLegal_legal {base : Scene} {r : Route} (candPts : List Point)
    (h : legal base r) : legal base (replaceIfLegal base r candPts) := by
  unfold replaceIfLegal
  dsimp only
  split
  · next hc => exact ⟨hc.2.1, hc.2.2⟩
  · exact h

private theorem legalRoutes {s : Scene} (m : Model)
    (h : ∀ r ∈ s.routes, legal s r) : ∀ r ∈ s.routes.map (select m s), legal s r := by
  intro r hr
  obtain ⟨before, hb, rfl⟩ := List.mem_map.mp hr
  exact select_legal m (h before hb)

private theorem straightenWalk_legal (m : Model) (base : Scene) :
    ∀ (revPrefix suffix : List Route) (items : List Group),
      (∀ q ∈ suffix, legal base q) →
      ∀ q ∈ (straightenWalk m base revPrefix suffix items).1, legal base q
  | _, [], _, _ => fun _ hq => nomatch hq
  | revPrefix, r :: suffix, items, hok => by
    have hr : legal base r := hok r (List.Mem.head suffix)
    have hsuf : ∀ x ∈ suffix, legal base x := fun x hx => hok x (List.Mem.tail r hx)
    unfold straightenWalk
    dsimp only
    cases DirectStraighten.straightenOne m
        { base with routes := revPrefix.reverse ++ (r :: suffix), items := items }
        revPrefix.length r with
    | none =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hrest
      · exact hr
      · exact straightenWalk_legal m base (r :: revPrefix) suffix items hsuf q hrest
    | some candPts =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hrest
      · exact replaceIfLegal_legal candPts hr
      · exact straightenWalk_legal m base
          (replaceIfLegal base r candPts :: revPrefix) suffix _ hsuf q hrest

private theorem finish_legalRoutes (m : Model) (result : Layered.FamilyResult)
    (h : ∀ r ∈ result.scene.routes, legal result.scene r) :
    ∀ r ∈ (finish m result).scene.routes, legal result.scene r := by
  have h1 := legalRoutes m h
  unfold finish
  dsimp only
  split
  · exact h1
  · exact straightenWalk_legal m result.scene [] _ _ h1

private theorem finish_boxes_eq (m : Model) (result : Layered.FamilyResult) :
    (finish m result).scene.boxes = result.scene.boxes := by
  unfold finish
  dsimp only
  split <;> rfl

private theorem finish_labels_eq (m : Model) (result : Layered.FamilyResult) :
    (finish m result).scene.labels = result.scene.labels := by
  unfold finish
  dsimp only
  split <;> rfl

private theorem finish_canvas_eq (m : Model) (result : Layered.FamilyResult) :
    (finish m result).scene.canvas = result.scene.canvas := by
  unfold finish
  dsimp only
  split <;> rfl

private theorem owners {d e : LayoutDump} (hb : d.boxes = e.boxes)
    (hr : d.routes.map relation = e.routes.map relation) (l : Label) :
    d.labelOwnerAnc l = e.labelOwnerAnc l := by
  have h := find?_tuple_of_map_eq l.owner hr
  have ha := ancestors_boxes_eq hb
  unfold LayoutDump.labelOwnerAnc
  cases hf : d.routes.find? (fun r => r.id == l.owner) <;>
    cases hg : e.routes.find? (fun r => r.id == l.owner) <;>
    simp only [hf, hg, Option.map_none, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  · exact congrArg (l.owner :: ·) (ha l.owner)
  · contradiction
  · contradiction
  · simp only [ha, h.1, h.2]

private theorem transport (s next : Scene) (boxes : next.boxes = s.boxes)
    (routes : next.routes.map relation = s.routes.map relation)
    (valid : ∀ r ∈ next.routes, legal s r) :
    Validator.C4 next.layoutDump ∧ Validator.C5 next.layoutDump ∧ Validator.C6 next.layoutDump ∧
    (∀ l, next.layoutDump.labelOwnerAnc l = s.layoutDump.labelOwnerAnc l) := by
  have hb : next.layoutDump.boxes = s.layoutDump.boxes := boxes
  refine ⟨fun r hr => (valid r hr).1, (Validator.c5_iff _).mp ?_,
    (Validator.c6_iff _).mp ?_, owners hb routes⟩
  · apply List.all_eq_true.mpr
    intro r hr
    have h := (valid r hr).2
    rw [clear, Bool.and_eq_true] at h
    have hp := h.1
    unfold Validator.routePortsOk LayoutDump.box? at hp ⊢
    rw [hb]
    exact hp
  · apply List.all_eq_true.mpr
    intro r hr
    have h := (valid r hr).2
    rw [clear, Bool.and_eq_true] at h
    have hc := h.2
    unfold Validator.routeClear
    rw [hb]
    simp only [routeScope_boxes_eq hb r]
    exact hc

theorem finish_valid (m : Model) {result : Layered.FamilyResult}
    (h : HardConstraints result.scene.layoutDump) : HardConstraints (finish m result).scene.layoutDump := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h
  have hp := List.all_eq_true.mp ((Validator.c5_iff _).mpr c5)
  have hc := List.all_eq_true.mp ((Validator.c6_iff _).mpr c6)
  have ok : ∀ r ∈ result.scene.routes, legal result.scene r := fun r hr =>
    ⟨c4 r hr, by rw [clear, Bool.and_eq_true]; exact ⟨hp r hr, hc r hr⟩⟩
  let next := (finish m result).scene
  have hb0 : next.boxes = result.scene.boxes := finish_boxes_eq m result
  have hl0 : next.labels = result.scene.labels := finish_labels_eq m result
  have hc0 : next.canvas = result.scene.canvas := finish_canvas_eq m result
  have hb : next.layoutDump.boxes = result.scene.layoutDump.boxes := hb0
  have hl : next.layoutDump.labels = result.scene.layoutDump.labels :=
    congrArg (List.map (·.toLabel)) hl0
  have hcanv : next.layoutDump.canvas = result.scene.layoutDump.canvas := hc0
  obtain ⟨n4, n5, n6, hs⟩ := transport result.scene next hb0 (finish_relations m result)
    (finish_legalRoutes m result ok)
  have n1 : Validator.C1 next.layoutDump := by
    unfold Validator.C1 Validator.canvasRect
    rw [hb, hcanv]
    exact c1
  have n2 : Validator.C2 next.layoutDump := by
    unfold Validator.C2
    rw [hb]
    exact c2
  have n3 : Validator.C3 next.layoutDump := by
    unfold Validator.C3 LayoutDump.box?
    rw [hb]
    exact c3
  refine ⟨n1, n2, n3, n4, n5, n6, ?_, ?_, ?_⟩
  · intro l hlm b hmem he ho
    rw [hl] at hlm
    rw [hb] at hmem
    rw [hs] at ho
    exact c7 l hlm b hmem he ho
  · intro g hg hrole b hmem hne h1 h2
    rw [hb] at hg hmem
    rw [ancestors_boxes_eq hb] at h1 h2
    exact c8.1 g hg hrole b hmem hne h1 h2
  · intro g hg hrole l hlm
    rw [hb] at hg
    rw [hl] at hlm
    exact c8.2 g hg hrole l hlm

end Elegant.Direct
