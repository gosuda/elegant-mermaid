import Elegant.Layered.Pipeline
import Std.Data.HashSet

set_option autoImplicit false

namespace Elegant
namespace Kinds
namespace Flowchart

def feedbackIds (m : Model) : Std.HashSet String :=
  let nodes := m.boxes.filter (fun b => b.role == .node)
  let index : Std.HashMap String Nat :=
    nodes.zipIdx.foldl (fun acc p => acc.insert p.1.id p.2) ∅
  let eligible : List (ModelRoute × Nat × Nat × Nat) :=
    m.routes.zipIdx.filterMap (fun p =>
      match index.get? p.1.fromId, index.get? p.1.toId with
      | some a, some b =>
        if p.1.fromId == p.1.toId then none else some (p.1, a, b, p.2)
      | _, _ => none)
  let graph : Layered.Graph :=
    { nodes := nodes.zipIdx.map (fun p => { decl := p.2, w := 0, h := 0 })
      edges := eligible.map (fun e => ⟨e.2.1, e.2.2.1, 1, e.2.2.2, false⟩)
      slot := 0 }
  let labelled : Std.HashSet String :=
    m.labels.foldl (fun acc l => acc.insert l.owner) ∅
  let unlabelledPairs : Std.HashSet (String × String) :=
    m.routes.foldl
      (fun acc r => if labelled.contains r.id then acc else acc.insert (r.fromId, r.toId)) ∅
  ((Layered.breakCycles graph).edges.zip eligible).foldl (fun acc p =>
    let r := p.2.1
    if p.1.reversed && (labelled.contains r.id ||
        !unlabelledPairs.contains (r.toId, r.fromId)) then
      acc.insert r.id
    else acc) ∅

def reverseModel (ids : Std.HashSet String) (m : Model) : Model :=
  { m with routes := m.routes.map (fun r =>
      if ids.contains r.id then
        { r with
          fromId := r.toId,
          toId := r.fromId,
          markerStart := r.markerEnd,
          markerEnd := r.markerStart,
          fromSide := r.toSide,
          toSide := r.fromSide }
      else r) }

private def swappedMarkers : List Primitive → List Primitive
  | (a@(.markerRef _ _ _)) :: (b@(.markerRef _ _ _)) :: rest => b :: a :: rest
  | x :: xs => x :: swappedMarkers xs
  | [] => []

def restoreItems (ids : Std.HashSet String) (groups : List Group) : List Group :=
  groups.map (fun g =>
    if g.role == .edge && ids.contains g.owner then
      { g with items := swappedMarkers (g.items.map (fun p =>
          match p with
          | .polyline ps corner paint =>
            if paint.style == "edge" then .polyline ps.reverse corner paint else p
          | _ => p)) }
    else g)

def crossingCount (s : Scene) : Nat :=
  let segments := s.routes.map (fun r => r.points.zip r.points.tail)
  segments.zipIdx.foldl (fun total a =>
    (segments.drop (a.2 + 1)).foldl (fun n bs =>
      a.1.foldl (fun m x =>
        bs.foldl (fun count y => if softCost.properCross x y then count + 1 else count) m) n) total) 0

def feedbackImproves (base trial : Scene) (crossings : Nat) : Bool :=
  match softCost base, softCost trial with
  | .ok baseCost, .ok trialCost =>
    decide (trialCost ≤ baseCost) &&
      decide (crossingCount trial < crossings)
  | _, _ => false

theorem feedbackImproves_spec {base trial : Scene} {crossings : Nat}
    (h : feedbackImproves base trial crossings = true) :
    crossingCount trial < crossings ∧
      ∃ a b, softCost base = .ok a ∧ softCost trial = .ok b ∧ b ≤ a := by
  unfold feedbackImproves at h
  split at h
  · rename_i a b ha hb
    obtain ⟨hle, hlt⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨of_decide_eq_true hlt, a, b, ha, hb, of_decide_eq_true hle⟩
  · contradiction

end Flowchart
end Kinds
end Elegant
