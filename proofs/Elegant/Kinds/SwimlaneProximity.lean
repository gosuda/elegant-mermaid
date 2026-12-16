import Elegant.Layered.LaneEnds
import Elegant.Layered.LaneBandsLabelClauses

set_option autoImplicit false

namespace Elegant
namespace Kinds
namespace Swimlane

def nearGap : Int := max 1 (LayoutConst.slot.get Profile.vector / 3)

theorem nearGap_pos : 0 < nearGap := by
  unfold nearGap
  omega

def nearPad (r : Rect) : Rect :=
  ⟨r.x - nearGap, r.y - nearGap, r.w + 2 * nearGap, r.h + 2 * nearGap⟩

theorem nearPad_not_meet {r b : Rect} (h : ¬(nearPad r).meetsInterior b) :
    ¬r.meetsInterior b := by
  intro hm
  apply h
  have hG : 0 < nearGap := nearGap_pos
  unfold Rect.meetsInterior at hm ⊢
  unfold nearPad
  dsimp only
  omega

theorem nearPad_contained_strict {r g : Rect} (h : g.Contained (nearPad r)) :
    g.StrictInside r := by
  have hG : 0 < nearGap := nearGap_pos
  unfold Rect.Contained at h
  unfold Rect.StrictInside
  unfold nearPad at h
  dsimp only at h
  omega

abbrev boxClear (b : Box) (p : Rect) : Prop :=
  (b.exclusive = true → ¬p.meetsInterior b.rect) ∧
  (b.role = "group" → ¬p.meetsInterior b.rect ∨ b.rect.Contained p) ∧
  (b.role ≠ "group" → ¬p.meetsInterior b.rect)

theorem boxClear_c8b {b : Box} {r : Rect} (h : boxClear b (nearPad r))
    (hg : b.role = "group") :
    Disjoint b.rect r ∨ b.rect.StrictInside r := by
  rcases h.2.1 hg with hnot | hcont
  · left
    intro hm
    exact nearPad_not_meet hnot ((Rect.meetsInterior_comm r b.rect).mpr hm)
  · right
    exact nearPad_contained_strict hcont

def segList : List Point → List (Point × Point)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: segList (b :: rest)

def segGap (a b : Point) (r : Rect) : Int :=
  max 0 (max (min a.x b.x - (r.x + r.w))
    (max (r.x - max a.x b.x)
      (max (min a.y b.y - (r.y + r.h)) (r.y - max a.y b.y))))

abbrev nearOwner (pts : List Point) (r : Rect) : Prop :=
  ∃ seg ∈ segList pts, seg.1 ≠ seg.2 ∧
    (seg.1.x = seg.2.x ∨ seg.1.y = seg.2.y) ∧ segGap seg.1 seg.2 r ≤ nearGap

def titleClearB (s : Scene) (p : Rect) : Bool :=
  s.items.all fun g =>
    if g.role == .group then
      g.items.all fun item =>
        match item with
        | .text t => !(decide (p.meetsInterior t.rect))
        | _ => true
    else true

abbrev feasibleNear (s : Scene) (ownerId : String) (others : List Rect)
    (cand : Rect) : Prop :=
  (0 ≤ (nearPad cand).x ∧ 0 ≤ (nearPad cand).y ∧
    (nearPad cand).x + (nearPad cand).w ≤ s.canvas.w ∧
    (nearPad cand).y + (nearPad cand).h ≤ s.canvas.h) ∧
  (∀ b ∈ s.boxes, boxClear b (nearPad cand)) ∧
  titleClearB s (nearPad cand) = true ∧
  (∀ o ∈ others, ¬(nearPad cand).meetsInterior o) ∧
  (∀ r ∈ s.routes, ∀ seg ∈ segList r.points, seg.1 ≠ seg.2 →
    (if r.id = ownerId then nearGap else 2 * nearGap) ≤ segGap seg.1 seg.2 cand)

def alongTries (lo hi orig : Int) : List Int :=
  let clamped := max lo (min orig hi)
  let mid := (lo + hi) / 2
  if mid = clamped then [clamped] else [clamped, mid]

def verticalCands (a b : Point) (r : Rect) : List Rect :=
  let lo := min a.y b.y + nearGap
  let hi := max a.y b.y - nearGap - r.h
  if lo ≤ hi then
    (alongTries lo hi r.y).flatMap fun t =>
      [⟨a.x + nearGap, t, r.w, r.h⟩, ⟨a.x - nearGap - r.w, t, r.w, r.h⟩]
  else []

def horizontalCands (a b : Point) (r : Rect) : List Rect :=
  let lo := min a.x b.x + nearGap
  let hi := max a.x b.x - nearGap - r.w
  if lo ≤ hi then
    (alongTries lo hi r.x).flatMap fun t =>
      [⟨t, a.y + nearGap, r.w, r.h⟩, ⟨t, a.y - nearGap - r.h, r.w, r.h⟩]
  else []

def segCandidates (a b : Point) (r : Rect) : List Rect :=
  if a = b then []
  else if a.x = b.x then verticalCands a b r
  else if a.y = b.y then horizontalCands a b r
  else []

def routeCandidates (pts : List Point) (r : Rect) : List Rect :=
  (segList pts).flatMap fun seg => segCandidates seg.1 seg.2 r

def dispCost (orig cand : Rect) : Nat :=
  (cand.x - orig.x).natAbs + (cand.y - orig.y).natAbs

def pickBest (orig : Rect) : List Rect → Option Rect
  | [] => none
  | c :: cs =>
    match pickBest orig cs with
    | none => some c
    | some b => if dispCost orig c ≤ dispCost orig b then some c else some b

theorem pickBest_mem {orig : Rect} {l : List Rect} {r : Rect}
    (h : pickBest orig l = some r) : r ∈ l := by
  revert h
  induction l with
  | nil =>
    intro h
    simp [pickBest] at h
  | cons c cs ih =>
    intro h
    cases hcs : pickBest orig cs with
    | none =>
      have hpe : pickBest orig (c :: cs) = some c := by simp [pickBest, hcs]
      rw [hpe] at h
      have hcr : c = r := Option.some.inj h
      subst hcr
      exact List.Mem.head cs
    | some b =>
      by_cases hcost : dispCost orig c ≤ dispCost orig b
      · have hpe : pickBest orig (c :: cs) = some c := by simp [pickBest, hcs, hcost]
        rw [hpe] at h
        have hcr : c = r := Option.some.inj h
        subst hcr
        exact List.Mem.head cs
      · have hpe : pickBest orig (c :: cs) = some b := by simp [pickBest, hcs, hcost]
        rw [hpe] at h
        have hbr : b = r := Option.some.inj h
        subst hbr
        exact List.Mem.tail c (ih hcs)

def feasCands (s : Scene) (lab : SceneLabel) (others : List Rect)
    (pts : List Point) : List Rect :=
  (routeCandidates pts lab.rect).filter fun c =>
    decide (feasibleNear s lab.owner others c)

def chosenRect (s : Scene) (lab : SceneLabel) (others : List Rect) : Rect :=
  if lab.rect.w ≤ 0 ∨ lab.rect.h ≤ 0 then lab.rect
  else
    match s.routes.find? (fun r => r.id == lab.owner) with
    | none => lab.rect
    | some owner =>
      if nearOwner owner.points lab.rect then lab.rect
      else (pickBest lab.rect (feasCands s lab others owner.points)).getD lab.rect

theorem chosenRect_spec (s : Scene) (lab : SceneLabel) (others : List Rect) :
    chosenRect s lab others = lab.rect ∨
      feasibleNear s lab.owner others (chosenRect s lab others) := by
  by_cases htext : lab.rect.w ≤ 0 ∨ lab.rect.h ≤ 0
  · left
    simp [chosenRect, htext]
  · cases hroute : s.routes.find? (fun r => r.id == lab.owner) with
    | none =>
      left
      simp [chosenRect, htext, hroute]
    | some owner =>
      by_cases hnear : nearOwner owner.points lab.rect
      · left
        simp [chosenRect, htext, hroute, hnear]
      · cases hpick : pickBest lab.rect (feasCands s lab others owner.points) with
        | none =>
          left
          simp [chosenRect, htext, hroute, hnear, hpick]
        | some cand =>
          right
          have hmem : cand ∈ feasCands s lab others owner.points :=
            pickBest_mem hpick
          have hfeas : feasibleNear s lab.owner others cand := by
            unfold feasCands at hmem
            have hf := (List.mem_filter.mp hmem).2
            exact of_decide_eq_true hf
          simpa [chosenRect, htext, hroute, hnear, hpick] using hfeas

def placeOneLabel (s : Scene) (lab : SceneLabel) (others : List Rect) :
    SceneLabel :=
  { lab with rect := chosenRect s lab others }

abbrev labelCorr (s : Scene) (orig out : SceneLabel) : Prop :=
  orig.id = out.id ∧ orig.owner = out.owner ∧
    (out.rect = orig.rect ∨ ∀ b ∈ s.boxes, boxClear b (nearPad out.rect))

def processLabels (s : Scene) (placed : List Rect) : List SceneLabel → List SceneLabel
  | [] => []
  | lab :: rest =>
    let out := placeOneLabel s lab (placed ++ rest.map (·.rect))
    out :: processLabels s (out.rect :: placed) rest

theorem processLabels_corr (s : Scene) (placed : List Rect) (rest : List SceneLabel)
    (hrest : ∀ x ∈ rest, x ∈ s.labels) :
    ∀ out ∈ processLabels s placed rest, ∃ orig ∈ s.labels, labelCorr s orig out := by
  induction rest generalizing placed with
  | nil => simp [processLabels]
  | cons lab rest ih =>
    intro out hout
    rw [processLabels, List.mem_cons] at hout
    rcases hout with rfl | htail
    · refine ⟨lab, hrest lab (List.Mem.head rest), rfl, rfl, ?_⟩
      rcases chosenRect_spec s lab (placed ++ rest.map (·.rect)) with hrect | hfeas
      · exact Or.inl hrect
      · exact Or.inr hfeas.2.1
    · exact ih _ (fun x hx => hrest x (List.Mem.tail lab hx)) out htail

def nearCaptions (s : Scene) : Scene :=
  let placed := processLabels s [] s.labels
  let moved : List Layered.LaneBands.LabelRelocation :=
    (s.labels.zip placed).filterMap fun p =>
      if p.2.rect = p.1.rect then none
      else some ⟨p.1.owner, p.1.rect, p.2.rect⟩
  { s with
    labels := placed
    items := s.items.map fun g =>
      { g with items := g.items.map (Layered.LaneBands.moveMatchingText moved g.owner) } }

theorem nearCaptions_valid (s : Scene) (h : HardConstraints s.layoutDump) :
    HardConstraints (nearCaptions s).layoutDump := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hplaced : ∀ out ∈ processLabels s [] s.labels,
      ∃ orig ∈ s.labels, labelCorr s orig out :=
    processLabels_corr s [] s.labels (fun _ hx => hx)
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_⟩
  · intro r hr b hb hex hnot
    have hr' : r ∈ s.routes := hr
    have hb' : b ∈ s.boxes := hb
    have hscope : (nearCaptions s).layoutDump.routeScope r =
        s.layoutDump.routeScope r := by
      unfold LayoutDump.routeScope
      simp only [Layered.LaneBands.ancestors_congr_boxes (d := (nearCaptions s).layoutDump)
        (e := s.layoutDump) (by rfl)]
    rw [hscope] at hnot
    exact h6 r hr' b hb' hex hnot
  · intro l hl b hb hex hnot
    have hb' : b ∈ s.boxes := hb
    have hl' : l ∈ (processLabels s [] s.labels).map (·.toLabel) := hl
    obtain ⟨out, hout, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨orig, horig, hcorr⟩ := hplaced out hout
    obtain ⟨_, hown, hcase⟩ := hcorr
    have hanc := Layered.LaneBands.labelOwnerAnc_congr_owner
      (d := (nearCaptions s).layoutDump) (e := s.layoutDump)
      (l₁ := out.toLabel) (l₂ := orig.toLabel) (by rfl) (by rfl) hown.symm
    rw [hanc] at hnot
    have hrOut : out.toLabel.rect = out.rect := rfl
    have hrOrig : orig.toLabel.rect = orig.rect := rfl
    rcases hcase with hrect | hbox
    · have h7o := h7 orig.toLabel
        (List.mem_map.mpr ⟨orig, horig, rfl⟩) b hb' hex hnot
      rw [hrOrig] at h7o
      rw [hrOut, hrect]
      exact h7o
    · have hclear := hbox b hb'
      rw [hrOut]
      exact nearPad_not_meet (hclear.1 hex)
  · intro g hg hgrole b hb hne hn1 hn2
    have hg' : g ∈ s.boxes := hg
    have hb' : b ∈ s.boxes := hb
    rw [Layered.LaneBands.ancestors_congr_boxes (d := (nearCaptions s).layoutDump)
      (e := s.layoutDump) (by rfl) b.id] at hn1
    rw [Layered.LaneBands.ancestors_congr_boxes (d := (nearCaptions s).layoutDump)
      (e := s.layoutDump) (by rfl) g.id] at hn2
    exact h8.1 g hg' hgrole b hb' hne hn1 hn2
  · intro g hg hgrole l hl
    have hg' : g ∈ s.boxes := hg
    have hl' : l ∈ (processLabels s [] s.labels).map (·.toLabel) := hl
    obtain ⟨out, hout, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨orig, horig, hcorr⟩ := hplaced out hout
    obtain ⟨_, _, hcase⟩ := hcorr
    have hrOut : out.toLabel.rect = out.rect := rfl
    have hrOrig : orig.toLabel.rect = orig.rect := rfl
    rcases hcase with hrect | hbox
    · have h8o := h8.2 g hg' hgrole orig.toLabel
        (List.mem_map.mpr ⟨orig, horig, rfl⟩)
      rw [hrOrig] at h8o
      rw [hrOut, hrect]
      exact h8o
    · have hclear := hbox g hg'
      rw [hrOut]
      exact boxClear_c8b hclear hgrole

end Swimlane
end Kinds
end Elegant
