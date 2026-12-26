import Elegant.Direct
import Elegant.DirectPaint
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

def finish (m : Model) (result : Layered.FamilyResult) : Layered.FamilyResult :=
  let s := result.scene
  let routes := s.routes.map (select m s)
  { result with scene := { s with routes, items := paint m s routes } }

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

theorem finish_relations (m : Model) (result : Layered.FamilyResult) :
    (finish m result).scene.routes.map (fun r => (r.id, r.fromId, r.toId, r.orthogonal)) =
    result.scene.routes.map (fun r => (r.id, r.fromId, r.toId, r.orthogonal)) := by
  change (result.scene.routes.map (select m result.scene)).map relation =
    result.scene.routes.map relation
  rw [List.map_map]
  exact List.map_congr_left fun r _ => (select_relation m result.scene r).1

theorem finish_points_le (m : Model) (result : Layered.FamilyResult) :
    ((finish m result).scene.routes.map (·.points.length)).sum ≤
      (result.scene.routes.map (·.points.length)).sum := by
  change ((result.scene.routes.map (select m result.scene)).map (·.points.length)).sum ≤ _
  generalize result.scene.routes = rs
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (select_relation m result.scene r).2 ih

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

private theorem legalRoutes {s : Scene} (m : Model)
    (h : ∀ r ∈ s.routes, legal s r) : ∀ r ∈ s.routes.map (select m s), legal s r := by
  intro r hr
  obtain ⟨before, hb, rfl⟩ := List.mem_map.mp hr
  exact select_legal m (h before hb)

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
  have hb : next.layoutDump.boxes = result.scene.layoutDump.boxes := rfl
  obtain ⟨n4, n5, n6, hs⟩ := transport result.scene next rfl (finish_relations m result)
    (legalRoutes m ok)
  refine ⟨c1, c2, c3, n4, n5, n6, ?_, ?_, c8.2⟩
  · intro l hl b hmem he ho
    rw [hs] at ho
    exact c7 l hl b hmem he ho
  · intro g hg hrole b hmem hne h1 h2
    rw [ancestors_boxes_eq hb] at h1 h2
    exact c8.1 g hg hrole b hmem hne h1 h2

end Elegant.Direct
