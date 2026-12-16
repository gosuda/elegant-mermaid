import Elegant.Layered.RouteTransport
import ElegantGeometry.Validator

set_option autoImplicit false

namespace Elegant
namespace Layered

def orientFeedbackRoute (flip : String → Bool) (r : Route) : Route :=
  if flip r.id then { r with fromId := r.toId, toId := r.fromId, points := r.points.reverse } else r

private theorem orientFeedbackRoute_id (flip : String → Bool) (r : Route) :
    (orientFeedbackRoute flip r).id = r.id := by
  cases h : flip r.id <;> simp [orientFeedbackRoute, h]

private theorem orientFeedbackRoute_orthogonal (flip : String → Bool) (r : Route) :
    (orientFeedbackRoute flip r).orthogonal = r.orthogonal := by
  cases h : flip r.id <;> simp [orientFeedbackRoute, h]

private theorem box_routes_update {d : LayoutDump} {rs : List Route} {s : String} :
    ({ d with routes := rs }).box? s = d.box? s := rfl

private theorem ancestors_go_congr {d₁ d₂ : LayoutDump} (hb : d₁.boxes = d₂.boxes)
    (k : Nat) (s : String) :
    LayoutDump.ancestors.go d₁ k s = LayoutDump.ancestors.go d₂ k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [LayoutDump.ancestors.go]
    have hbx : d₁.box? s = d₂.box? s := by simp only [LayoutDump.box?, hb]
    rw [hbx]
    cases _hx : d₂.box? s with
    | none => rfl
    | some b =>
      by_cases hp : b.parent = ""
      · simp only [hp, ↓reduceIte]
      · simp only [hp, ↓reduceIte, ih]

private theorem ancestors_routes_congr {d : LayoutDump} {rs : List Route} {s : String} :
    ({ d with routes := rs }).ancestors s = d.ancestors s := by
  have hb : ({ d with routes := rs }).boxes = d.boxes := rfl
  unfold LayoutDump.ancestors
  rw [hb]
  exact ancestors_go_congr hb d.boxes.length s

private theorem mem_routeScope_orient {d : LayoutDump} {flip : String → Bool} {r : Route}
    {x : String} :
    x ∈ ({ d with routes := d.routes.map (orientFeedbackRoute flip) }).routeScope
        (orientFeedbackRoute flip r) ↔
      x ∈ d.routeScope r := by
  cases h : flip r.id <;>
    simp [orientFeedbackRoute, h, LayoutDump.routeScope, ancestors_routes_congr] <;>
    grind

private theorem find_orient_map (flip : String → Bool) {d : LayoutDump} (owner : String) :
    (d.routes.map (orientFeedbackRoute flip)).find? (fun r => r.id == owner) =
      (d.routes.find? (fun r => r.id == owner)).map (orientFeedbackRoute flip) := by
  have hcomp : (fun r : Route => r.id == owner) ∘ orientFeedbackRoute flip =
      fun r : Route => r.id == owner := by
    funext r
    simp only [Function.comp_apply, orientFeedbackRoute_id]
  rw [List.find?_map, hcomp]

private theorem mem_labelOwnerAnc_orient {d : LayoutDump} {flip : String → Bool} {l : Label}
    {x : String} :
    x ∈ ({ d with routes := d.routes.map (orientFeedbackRoute flip) }).labelOwnerAnc l ↔
      x ∈ d.labelOwnerAnc l := by
  unfold LayoutDump.labelOwnerAnc
  dsimp only
  rw [find_orient_map]
  cases _hr : d.routes.find? (fun r => r.id == l.owner) with
  | none => simp [ancestors_routes_congr]
  | some r =>
    simp only [Option.map_some, ancestors_routes_congr]
    cases h : flip r.id <;> simp [orientFeedbackRoute, h] <;> grind

theorem orientFeedbackRoute_valid (flip : String → Bool) {d : LayoutDump}
    (h : HardConstraints d) :
    HardConstraints { d with routes := d.routes.map (orientFeedbackRoute flip) } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have h8' : Validator.C8 { d with routes := d.routes.map (orientFeedbackRoute flip) } := by
    refine ⟨?_, h8.2⟩
    intro g hg hrole b hb hid ha hb2
    have hg' : g ∈ d.boxes := hg
    have hb' : b ∈ d.boxes := hb
    simp only [ancestors_routes_congr] at ha hb2
    exact h8.1 g hg' hrole b hb' hid ha hb2
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_, h8'⟩
  · intro r' hr' horth
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    have horth' : r.orthogonal = true := by
      simpa [orientFeedbackRoute_orthogonal] using horth
    have horths := h4 r hr horth'
    cases hflip : flip r.id with
    | false => simpa [orientFeedbackRoute, hflip] using horths
    | true => simpa [orientFeedbackRoute, hflip] using (isOrthogonal_reverse r.points).mpr horths
  · intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨p, q, fb, tb, hhead, hlast, hfrom, hto, hb1, hb2⟩ := h5 r hr
    cases hflip : flip r.id with
    | false =>
      refine ⟨p, q, fb, tb, ?_, ?_, ?_, ?_, hb1, hb2⟩
      · simpa [orientFeedbackRoute, hflip] using hhead
      · simpa [orientFeedbackRoute, hflip] using hlast
      · simpa [orientFeedbackRoute, hflip, box_routes_update] using hfrom
      · simpa [orientFeedbackRoute, hflip, box_routes_update] using hto
    | true =>
      refine ⟨q, p, tb, fb, ?_, ?_, ?_, ?_, hb2, hb1⟩
      · simpa [orientFeedbackRoute, hflip, List.head?_reverse] using hlast
      · simpa [orientFeedbackRoute, hflip, List.getLast?_reverse] using hhead
      · simpa [orientFeedbackRoute, hflip, box_routes_update] using hto
      · simpa [orientFeedbackRoute, hflip, box_routes_update] using hfrom
  · intro r' hr' b hb hex hscope
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    have hb' : b ∈ d.boxes := hb
    rw [mem_routeScope_orient] at hscope
    have hmiss := h6 r hr b hb' hex hscope
    cases hflip : flip r.id with
    | false => simpa [orientFeedbackRoute, hflip] using hmiss
    | true => simpa [orientFeedbackRoute, hflip] using not_hitsRect_reverse r.points b.rect hmiss
  · intro l hl b hb hex hscope
    have hl' : l ∈ d.labels := hl
    have hb' : b ∈ d.boxes := hb
    rw [mem_labelOwnerAnc_orient] at hscope
    exact h7 l hl' b hb' hex hscope

end Layered
end Elegant
