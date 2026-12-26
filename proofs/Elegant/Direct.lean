import Elegant.Scene

set_option autoImplicit false

namespace Elegant.Direct

private structure Span where
  x0 : Int
  y0 : Int
  x1 : Int
  y1 : Int
deriving DecidableEq, Repr

private def occupiedRect (r : Rect) : Span :=
  ⟨r.x, r.y, r.x + r.w, r.y + r.h⟩

private def spanOfPoints : List Point → Span
  | [] => ⟨0, 0, 0, 0⟩
  | p :: ps =>
    ps.foldl (fun b q => ⟨min b.x0 q.x, min b.y0 q.y, max b.x1 q.x, max b.y1 q.y⟩)
      ⟨p.x, p.y, p.x, p.y⟩

private def spanPair (p q : Point) : Span :=
  ⟨min p.x q.x, min p.y q.y, max p.x q.x, max p.y q.y⟩

private def nearSpan (a b : Span) (gap : Int) : Bool :=
  decide (a.x0 < b.x1 + gap ∧ b.x0 < a.x1 + gap ∧ a.y0 < b.y1 + gap ∧ b.y0 < a.y1 + gap)

private def containsSpan (outer inner : Span) : Bool :=
  decide (outer.x0 ≤ inner.x0 ∧ outer.y0 ≤ inner.y0 ∧ inner.x1 ≤ outer.x1 ∧ inner.y1 ≤ outer.y1)

private def facesSpan (box line : Span) : Bool :=
  if line.x0 == line.x1 then
    decide (box.x0 < line.x0 ∧ line.x0 < box.x1 ∧ (box.y1 = line.y0 ∨ box.y0 = line.y1))
  else
    decide (box.y0 < line.y0 ∧ line.y0 < box.y1 ∧ (box.x1 = line.x0 ∨ box.x0 = line.x1))

private def nodeSpan (s : Scene) (id : String) : Span :=
  match s.boxes.find? (fun b => b.id == id && b.role == "node") with
  | some b => occupiedRect b.rect
  | none => ⟨0, 0, 0, 0⟩

private def centered (axisY : Bool) (gap : Int) (box : Span) (p : Point) : Bool :=
  let lo := if axisY then box.y0 else box.x0
  let hi := if axisY then box.y1 else box.x1
  let c := if axisY then p.y else p.x
  decide (c = lo + (hi - lo) / 2 ∧ lo + gap < c ∧ c + gap < hi)

private def gapOf (m : Model) : Int :=
  match m.profile with
  | .vector => 256
  | .cell => 1

private def portGapOf (m : Model) : Int :=
  match m.profile with
  | .vector => 512
  | .cell => 1

private def clearsHeadings (s : Scene) (gap : Int) (span : Span) : Bool :=
  s.items.all (fun g =>
    if g.role = .group then
      g.items.all (fun item =>
        match item with
        | .text t => !nearSpan span (occupiedRect t.rect) gap
        | _ => true)
    else true)

private def clearsBoxes (s : Scene) (gap : Int) (span : Span) (fromId toId : String) : Bool :=
  let fromBox := nodeSpan s fromId
  let toBox := nodeSpan s toId
  s.boxes.all (fun b =>
    if b.id == fromId || b.id == toId then true
    else if b.role == "group" && !b.exclusive &&
        (s.kind == "architecture" ||
          (containsSpan (occupiedRect b.rect) fromBox &&
            containsSpan (occupiedRect b.rect) toBox)) then true
    else !nearSpan span (occupiedRect b.rect) gap)

private def clearSpan (s : Scene) (gap portGap : Int) (span : Span) (route : Route) (peer : String) : Bool :=
  let a := route.id
  let b := peer
  clearsBoxes s gap span route.fromId route.toId &&
    s.labels.all (fun l =>
      !(decide (0 < l.rect.w ∧ 0 < l.rect.h) &&
        (l.owner == a || l.owner == b || nearSpan span (occupiedRect l.rect) portGap))) &&
    s.routes.all (fun q =>
      if q.id == a || q.id == b then true
      else !nearSpan span (spanOfPoints q.points) portGap) &&
    (if s.kind == "architecture" then clearsHeadings s gap span else true)

private def routedCorner (r : Route) : Bool :=
  match r.points.head?, r.points.getLast? with
  | some p, some q =>
    r.orthogonal && decide (r.fromId ≠ r.toId) && decide (3 ≤ r.points.length) &&
      decide ((p.x = q.x ∧ p.y ≠ q.y) ∨ (p.y = q.y ∧ p.x ≠ q.x)) &&
      (if p.x = q.x then r.points.any (fun a => decide (a.x ≠ p.x))
       else r.points.any (fun a => decide (a.y ≠ p.y)))
  | _, _ => false

private def excludedKind (m : Model) : Bool :=
  m.kind == "sequence" || m.kind == "gitgraph" || m.kind == "railroad" ||
    m.kind == "treeview" || m.kind == "timeline"

private def exchangeKind (m : Model) : Bool :=
  m.kind == "flowchart" || m.kind == "state" || m.kind == "class" ||
    m.kind == "requirement" || m.kind == "agentflow" || m.kind == "swimlane"

private def supportedShape (m : Model) (id : String) : Bool :=
  match m.boxes.find? (fun b => b.id == id) with
  | some b =>
    b.shape == "" || b.shape == "rect" || b.shape == "squareRect" ||
      b.shape == "roundedRect" || b.shape == "rounded"
  | none => false

private def endpointCount (s : Scene) (id : String) : Nat :=
  s.routes.foldl (fun acc q =>
    acc + (if q.fromId == id then 1 else 0) + (if q.toId == id then 1 else 0)) 0

private def peerRoute (s : Scene) (r : Route) : Option Route :=
  s.routes.find? (fun q => q.fromId == r.toId && q.toId == r.fromId && !(q.id == r.id))

private def shiftPoint (axisY : Bool) (off : Int) (p : Point) : Point :=
  if axisY then ⟨p.x, p.y - off⟩ else ⟨p.x - off, p.y⟩

private def signOff (m : Model) (p q : Point) : Int :=
  if decide (p.y > q.y ∨ p.x > q.x) then -gapOf m else gapOf m

private def exchangeCandidate (m : Model) (s : Scene) (r : Route) (p q : Point) : Option (Point × Point) :=
  match peerRoute s r with
  | none => none
  | some peer =>
    if exchangeKind m && supportedShape m r.fromId && supportedShape m r.toId &&
        endpointCount s r.fromId == 2 && endpointCount s r.toId == 2 &&
        r.orthogonal && peer.orthogonal &&
        decide (2 ≤ r.points.length) && decide (2 ≤ peer.points.length) &&
        (routedCorner r || routedCorner peer) &&
        decide (peer.points.head? = some q) && decide (peer.points.getLast? = some p) &&
        facesSpan (nodeSpan s r.fromId) (spanPair p q) &&
        facesSpan (nodeSpan s r.toId) (spanPair p q) &&
        centered (decide (p.y = q.y)) (gapOf m) (nodeSpan s r.fromId) p &&
        centered (decide (p.y = q.y)) (gapOf m) (nodeSpan s r.toId) q then
      if clearSpan s (gapOf m) (portGapOf m)
          (spanPair (shiftPoint (decide (p.y = q.y)) (signOff m p q) p)
            (shiftPoint (decide (p.y = q.y)) (-(signOff m p q)) q)) r peer.id then
        some (shiftPoint (decide (p.y = q.y)) (signOff m p q) p,
          shiftPoint (decide (p.y = q.y)) (signOff m p q) q)
      else none
    else none

private def ordinaryCandidate (m : Model) (s : Scene) (r : Route) (p q : Point) : Option (Point × Point) :=
  if routedCorner r &&
      facesSpan (nodeSpan s r.fromId) (spanPair p q) &&
      facesSpan (nodeSpan s r.toId) (spanPair p q) &&
      clearSpan s (gapOf m) (portGapOf m) (spanPair p q) r r.id then
    some (p, q)
  else none

def choose (m : Model) (s : Scene) (r : Route) : Option (Point × Point) :=
  if excludedKind m then none
  else
    match r.points.head?, r.points.getLast? with
    | some p, some q =>
      if decide ((p.x = q.x ∧ p.y ≠ q.y) ∨ (p.y = q.y ∧ p.x ≠ q.x)) then
        match exchangeCandidate m s r p q with
        | some c => some c
        | none => ordinaryCandidate m s r p q
      else none
    | _, _ => none

private theorem shiftPair_axis {p q : Point} (hpq : p.x = q.x ∨ p.y = q.y) (off : Int) :
    (shiftPoint (decide (p.y = q.y)) off p).x =
        (shiftPoint (decide (p.y = q.y)) off q).x ∨
      (shiftPoint (decide (p.y = q.y)) off p).y =
        (shiftPoint (decide (p.y = q.y)) off q).y := by
  by_cases hy : p.y = q.y
  · right
    simp [shiftPoint, hy]
  · have hx : p.x = q.x := hpq.resolve_right hy
    left
    simp [shiftPoint, hy, hx]

private theorem exchangeCandidate_axis {m : Model} {s : Scene} {r : Route} {p q : Point}
    {a b : Point} (hpq : p.x = q.x ∨ p.y = q.y)
    (h : exchangeCandidate m s r p q = some (a, b)) : a.x = b.x ∨ a.y = b.y := by
  unfold exchangeCandidate at h
  split at h
  · simp at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact shiftPair_axis hpq _
    · simp at h
  · simp at h

private theorem ordinaryCandidate_axis {m : Model} {s : Scene} {r : Route} {p q : Point}
    {a b : Point} (hpq : p.x = q.x ∨ p.y = q.y)
    (h : ordinaryCandidate m s r p q = some (a, b)) : a.x = b.x ∨ a.y = b.y := by
  unfold ordinaryCandidate at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hpq
  · simp at h

theorem choose_axis {m : Model} {s : Scene} {r : Route} {a b : Point}
    (h : choose m s r = some (a, b)) : a.x = b.x ∨ a.y = b.y := by
  unfold choose at h
  by_cases hex : excludedKind m = true
  · simp [hex] at h
  cases hhead : r.points.head? with
  | none => simp [hex, hhead] at h
  | some p =>
    cases hlast : r.points.getLast? with
    | none => simp [hex, hhead, hlast] at h
    | some q =>
      by_cases haligned : (p.x = q.x ∧ p.y ≠ q.y) ∨ (p.y = q.y ∧ p.x ≠ q.x)
      · have hpq : p.x = q.x ∨ p.y = q.y := by
          obtain h1 | h1 := haligned
          · exact Or.inl h1.1
          · exact Or.inr h1.1
        simp [hex, hhead, hlast, haligned] at h
        cases hchoice : exchangeCandidate m s r p q with
        | some c =>
          obtain ⟨x, y⟩ := c
          simp [hchoice] at h
          obtain ⟨rfl, rfl⟩ := h
          exact exchangeCandidate_axis hpq hchoice
        | none =>
          simp [hchoice] at h
          exact ordinaryCandidate_axis hpq h
      · simp [hex, hhead, hlast, haligned] at h

end Elegant.Direct
