import Elegant.Kinds.Common

set_option autoImplicit false

namespace Elegant
namespace Kinds
namespace OutlinePorts

inductive PortGeometry where
  | diamond | ellipse
deriving DecidableEq

private def baseShape (shape : String) : String := (shape.splitOn ":").headD ""

private def portGeometry (shape : String) : Option PortGeometry :=
  match baseShape shape with
  | "choice" => some .diamond
  | "sm-circ" | "fr-circ" | "usecaseEllipse" | "usecaseBusiness" => some .ellipse
  | _ => none

def diamondReach (R Q k : Nat) : Nat := R * (Q - k) / Q

def ellipseReach (R Q k : Nat) : Nat := Nat.sqrt (R * R * (Q * Q - k * k) / (Q * Q))

theorem diamondReach_le {R Q k : Nat} : diamondReach R Q k ≤ R := by
  unfold diamondReach
  apply Nat.div_le_of_le_mul
  calc R * (Q - k) ≤ R * Q := Nat.mul_le_mul_left R (Nat.sub_le Q k)
    _ = Q * R := Nat.mul_comm R Q

theorem diamondReach_mul_le {R Q k : Nat} :
    Q * diamondReach R Q k ≤ R * (Q - k) := by
  unfold diamondReach
  exact Nat.mul_div_le (R * (Q - k)) Q

theorem diamondReach_lt {R Q k : Nat} (hQ : 0 < Q) :
    R * (Q - k) < Q * (diamondReach R Q k + 1) := by
  unfold diamondReach
  have h := Nat.lt_mul_of_div_lt (a := R * (Q - k)) (c := Q)
    (b := (R * (Q - k)) / Q + 1) (Nat.lt_succ_self _) hQ
  exact lt_of_lt_of_eq h (Nat.mul_comm _ _)

theorem ellipseReach_sq_le {R Q k : Nat} :
    ellipseReach R Q k * ellipseReach R Q k ≤ R * R * (Q * Q - k * k) / (Q * Q) := by
  unfold ellipseReach
  exact Nat.sqrt_le _

theorem ellipseReach_lt_succ_sq {R Q k : Nat} :
    R * R * (Q * Q - k * k) / (Q * Q) <
      (ellipseReach R Q k + 1) * (ellipseReach R Q k + 1) := by
  unfold ellipseReach
  have h := Nat.lt_succ_sqrt (R * R * (Q * Q - k * k) / (Q * Q))
  simpa using h

theorem ellipseReach_le {R Q k : Nat} : ellipseReach R Q k ≤ R := by
  unfold ellipseReach
  by_cases h : Nat.sqrt (R * R * (Q * Q - k * k) / (Q * Q)) ≤ R
  · exact h
  · have hlt : R < Nat.sqrt (R * R * (Q * Q - k * k) / (Q * Q)) := by omega
    have hle : (R + 1) * (R + 1) ≤
        Nat.sqrt (R * R * (Q * Q - k * k) / (Q * Q)) *
          Nat.sqrt (R * R * (Q * Q - k * k) / (Q * Q)) :=
      Nat.mul_le_mul hlt hlt
    have hsq := Nat.sqrt_le (R * R * (Q * Q - k * k) / (Q * Q))
    have hinner : R * R * (Q * Q - k * k) / (Q * Q) ≤ R * R := by
      apply Nat.div_le_of_le_mul
      calc R * R * (Q * Q - k * k) ≤ R * R * (Q * Q) :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = (Q * Q) * (R * R) := Nat.mul_comm _ _
    have hexp : (R + 1) * (R + 1) = R * R + 2 * R + 1 := by
      simp [Nat.add_mul, Nat.mul_add]
      omega
    omega

private def reachOf (g : PortGeometry) (R Q k : Nat) : Nat :=
  match g with
  | .diamond => diamondReach R Q k
  | .ellipse => ellipseReach R Q k

private def projectPoint (g : PortGeometry) (r : Rect) (p adj : Point) : Point :=
  if adj.y = p.y ∧ adj.x ≠ p.x then
    let R := Int.fdiv r.w 2
    let Q := Int.fdiv r.h 2
    let k := (p.y - (r.y + Q)).natAbs
    if 0 < R ∧ 0 < Q ∧ k ≤ Q.toNat then
      let reach := (reachOf g R.toNat Q.toNat k : Int)
      if p.x = r.x ∧ adj.x < p.x then ⟨r.x + R - reach, p.y⟩
      else if p.x = r.x + r.w ∧ adj.x > p.x then ⟨r.x + R + reach, p.y⟩
      else p
    else p
  else if adj.x = p.x ∧ adj.y ≠ p.y then
    let R := Int.fdiv r.h 2
    let Q := Int.fdiv r.w 2
    let k := (p.x - (r.x + Q)).natAbs
    if 0 < R ∧ 0 < Q ∧ k ≤ Q.toNat then
      let reach := (reachOf g R.toNat Q.toNat k : Int)
      if p.y = r.y ∧ adj.y < p.y then ⟨p.x, r.y + R - reach⟩
      else if p.y = r.y + r.h ∧ adj.y > p.y then ⟨p.x, r.y + R + reach⟩
      else p
    else p
  else p

private def eligibleTarget (m : Model) (s : Scene) (id : String) :
    Option (Rect × PortGeometry) :=
  match m.boxes.find? (fun b => b.id == id), s.boxes.find? (fun b => b.id == id) with
  | some mb, some pb =>
    if mb.role = .node then (portGeometry mb.shape).map fun g => (pb.rect, g) else none
  | _, _ => none

private def port (m : Model) (s : Scene) (id : String) (p adjacent : Point) : Point :=
  match eligibleTarget m s id with
  | some (r, g) => projectPoint g r p adjacent
  | none => p

private def replaceEnds (points : List Point) (start finish : Point) :
    String → List Primitive → List Primitive
  | _, [] => []
  | firstMarker, item :: rest =>
    match item with
    | .markerRef name _ axis =>
      .markerRef name (if firstMarker.isEmpty then finish else start) axis ::
        replaceEnds points start finish "" rest
    | .polyline ps corner paint =>
      let line := if paint.style == "edge" then points else ps
      .polyline line corner paint :: replaceEnds points start finish firstMarker rest
    | other => other :: replaceEnds points start finish firstMarker rest

private def adjustGroup (m : Model) (s : Scene) (group : Group) : Group := Id.run do
  if group.role != .edge then return group
  let some route := s.routes.find? (fun r => r.id == group.owner) | return group
  let some model := m.routes.find? (fun r => r.id == group.owner) | return group
  let points := route.points
  if points.length < 2 then return group
  let i := points.length - 1
  let start := port m s route.fromId (points.getD 0 default) (points.getD 1 default)
  let finish := port m s route.toId (points.getD i default) (points.getD (i - 1) default)
  let line := (points.set 0 start).set i finish
  let marker := Common.sceneMarker model.markerStart
  return { group with items := replaceEnds line start finish marker group.items }

def project (m : Model) (s : Scene) (items : List Group) : List Group :=
  if s.profile = .cell then items else items.map (adjustGroup m s)

end OutlinePorts
end Kinds
end Elegant
