import Elegant.Kinds.Common
import ElegantGeometry.Trig

set_option autoImplicit false

namespace Elegant
namespace Kinds
namespace OutlinePorts

inductive PortGeometry where
  | diamond | ellipse | cylinder | stadium | hexagon
  | leanRight | leanLeft | trapBottom | trapTop | odd | document
deriving DecidableEq

private def baseShape (shape : String) : String := (shape.splitOn ":").headD ""

private def portGeometry (shape : String) : Option PortGeometry :=
  match baseShape shape with
  | "choice" | "diamond" | "diam" | "bpmn-gateway" => some .diamond
  | "sm-circ" | "fr-circ" | "usecaseEllipse" | "usecaseBusiness"
  | "circle" | "f-circ" | "cross-circ" | "iconCircle"
  | "doublecircle" | "dbl-circ" | "bpmn-start" | "bpmn-end"
  | "bpmn-intermediate" | "bpmn-boundary" | "ellipse" => some .ellipse
  | "cylinder" | "cyl" | "h-cyl" | "lin-cyl" | "bpmn-data-store" => some .cylinder
  | "stadium" => some .stadium
  | "hexagon" | "hex" => some .hexagon
  | "lean_right" | "lean-r" => some .leanRight
  | "lean_left" | "lean-l" => some .leanLeft
  | "trapezoid" | "trap-b" => some .trapBottom
  | "inv_trapezoid" | "trap-t" => some .trapTop
  | "odd" => some .odd
  | "doc" | "lin-doc" => some .document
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

private def symmetricPoint (diamond : Bool) (r : Rect) (p adj : Point) : Point :=
  let reachFn := if diamond then diamondReach else ellipseReach
  if adj.y = p.y ∧ adj.x ≠ p.x then
    let R := Int.tdiv r.w 2
    let Q := Int.tdiv r.h 2
    let k := (p.y - (r.y + Q)).natAbs
    if 0 < R ∧ 0 < Q ∧ k ≤ Q.toNat then
      let reach := (reachFn R.toNat Q.toNat k : Int)
      if p.x = r.x ∧ adj.x < p.x then ⟨r.x + R - reach, p.y⟩
      else if p.x = r.x + r.w ∧ adj.x > p.x then ⟨r.x + R + reach, p.y⟩
      else p
    else p
  else if adj.x = p.x ∧ adj.y ≠ p.y then
    let R := Int.tdiv r.h 2
    let Q := Int.tdiv r.w 2
    let k := (p.x - (r.x + Q)).natAbs
    if 0 < R ∧ 0 < Q ∧ k ≤ Q.toNat then
      let reach := (reachFn R.toNat Q.toNat k : Int)
      if p.y = r.y ∧ adj.y < p.y then ⟨p.x, r.y + R - reach⟩
      else if p.y = r.y + r.h ∧ adj.y > p.y then ⟨p.x, r.y + R + reach⟩
      else p
    else p
  else p

private def cylinderPoint (r : Rect) (p adj : Point) : Point :=
  if adj.x = p.x ∧ adj.y ≠ p.y then
    let ry := min 384 (Int.tdiv r.h 4)
    let Q := Int.tdiv r.w 2
    let k := (p.x - (r.x + Q)).natAbs
    if 0 < ry ∧ 0 < Q ∧ k ≤ Q.toNat then
      let reach := (ellipseReach ry.toNat Q.toNat k : Int)
      if p.y = r.y ∧ adj.y < p.y then ⟨p.x, r.y + ry - reach⟩
      else if p.y = r.y + r.h ∧ adj.y > p.y then ⟨p.x, r.y + r.h - ry + reach⟩
      else p
    else p
  else p

private def stadiumHorizontalCapPoint (r : Rect) (rad : Int) (p adj : Point) : Point :=
  if adj.y = p.y ∧ adj.x ≠ p.x then
    let cy := r.y + Int.tdiv r.h 2
    let k := (p.y - cy).natAbs
    if k ≤ rad.toNat then
      let reach := (Nat.sqrt (rad.toNat * rad.toNat - k * k) : Int)
      if p.x = r.x ∧ adj.x < p.x then ⟨r.x + rad - reach, p.y⟩
      else if p.x = r.x + r.w ∧ adj.x > p.x then ⟨r.x + r.w - rad + reach, p.y⟩
      else p
    else p
  else p

private def stadiumHorizontalVerticalPoint (r : Rect) (rad : Int) (p adj : Point) : Point :=
  if adj.x = p.x ∧ adj.y ≠ p.y then
    let cy := r.y + Int.tdiv r.h 2
    let leftCX := r.x + rad
    let rightCX := r.x + r.w - rad
    if leftCX ≤ p.x ∧ p.x ≤ rightCX then p
    else
      let cx := if rightCX < p.x then rightCX else leftCX
      let k := (p.x - cx).natAbs
      if k ≤ rad.toNat then
        let reach := (Nat.sqrt (rad.toNat * rad.toNat - k * k) : Int)
        if p.y = r.y ∧ adj.y < p.y then ⟨p.x, cy - reach⟩
        else if p.y = r.y + r.h ∧ adj.y > p.y then ⟨p.x, cy + reach⟩
        else p
      else p
  else p

private def stadiumVerticalCapPoint (r : Rect) (rad cx topCY bottomCY : Int)
    (p adj : Point) : Point :=
  if adj.x = p.x ∧ adj.y ≠ p.y then
    let k := (p.x - cx).natAbs
    if k ≤ rad.toNat then
      let reach := (Nat.sqrt (rad.toNat * rad.toNat - k * k) : Int)
      if p.y = r.y ∧ adj.y < p.y then ⟨p.x, topCY - reach⟩
      else if p.y = r.y + r.h ∧ adj.y > p.y then ⟨p.x, bottomCY + reach⟩
      else p
    else p
  else p

private def stadiumVerticalHorizontalPoint (r : Rect) (rad cx topCY bottomCY : Int)
    (p adj : Point) : Point :=
  if adj.y = p.y ∧ adj.x ≠ p.x then
    let capCY :=
      if p.y < topCY then some topCY
      else if bottomCY < p.y then some bottomCY
      else none
    match capCY with
    | none => p
    | some cy =>
      let k := (p.y - cy).natAbs
      if k ≤ rad.toNat then
        let reach := (Nat.sqrt (rad.toNat * rad.toNat - k * k) : Int)
        if p.x = r.x ∧ adj.x < p.x then ⟨cx - reach, p.y⟩
        else if p.x = r.x + r.w ∧ adj.x > p.x then ⟨cx + reach, p.y⟩
        else p
      else p
  else p

private def stadiumPoint (r : Rect) (p adj : Point) : Point :=
  let rad := Int.tdiv (min r.w r.h) 2
  if 0 < rad then
    if r.h > r.w then
      let cx := r.x + Int.tdiv r.w 2
      let topCY := r.y + rad
      let bottomCY := r.y + r.h - rad
      let horizontal := stadiumVerticalHorizontalPoint r rad cx topCY bottomCY p adj
      if horizontal ≠ p then horizontal
      else stadiumVerticalCapPoint r rad cx topCY bottomCY p adj
    else
      let horizontal := stadiumHorizontalCapPoint r rad p adj
      if horizontal ≠ p then horizontal
      else stadiumHorizontalVerticalPoint r rad p adj
  else p

private def documentWavePoint (r : Rect) (index : Int) : Point :=
  let amplitude := Int.tdiv r.h 8
  let baseline := r.y + r.h - amplitude
  let x := r.x + Int.fdiv (r.w * index) 32
  let y := baseline + Int.fdiv (amplitude * sinQ15 (index * 2048)) 32768
  ⟨x, y⟩

private def documentWaveY (r : Rect) (x : Int) : Int :=
  let points := (List.range 33).map fun (indexNat : Nat) =>
    let index : Int := indexNat
    documentWavePoint r index
  match points with
  | [] => r.y + r.h
  | first :: _ =>
    if x ≤ first.x then first.y
    else
      let segments := points.zip (points.tail)
      match segments.find? (fun segment => x ≤ segment.2.x) with
      | some (a, b) =>
        if b.x = a.x then b.y
        else a.y + Int.fdiv ((b.y - a.y) * (x - a.x)) (b.x - a.x)
      | none => (documentWavePoint r 32).y

private def documentPoint (r : Rect) (p adj : Point) : Point :=
  if adj.x = p.x ∧ adj.y ≠ p.y then
    if p.y = r.y + r.h ∧ adj.y > p.y then ⟨p.x, documentWaveY r p.x⟩ else p
  else p

private def hexagonPoint (r : Rect) (p adj : Point) : Point :=
  let inset := min (Int.tdiv r.h 2) (Int.tdiv r.w 4)
  let Q := Int.tdiv r.h 2
  let W2 := Int.tdiv r.w 2
  if 0 < Q ∧ 0 < W2 then
    if adj.y = p.y ∧ adj.x ≠ p.x then
      let k := (p.y - (r.y + Q)).natAbs
      if k ≤ Q.toNat then
        let shift := Int.tdiv (inset * (k : Int)) Q
        if p.x = r.x ∧ adj.x < p.x then ⟨r.x + shift, p.y⟩
        else if p.x = r.x + r.w ∧ adj.x > p.x then ⟨r.x + r.w - shift, p.y⟩
        else p
      else p
    else if adj.x = p.x ∧ adj.y ≠ p.y ∧ 0 < inset then
      let kx : Int := (p.x - (r.x + W2)).natAbs
      if W2 - inset < kx ∧ kx ≤ W2 then
        let shift := Int.tdiv (Q * (kx - (W2 - inset))) inset
        if p.y = r.y ∧ adj.y < p.y then ⟨p.x, r.y + shift⟩
        else if p.y = r.y + r.h ∧ adj.y > p.y then ⟨p.x, r.y + r.h - shift⟩
        else p
      else p
    else p
  else p

private def slantedPolygonPoints (g : PortGeometry) (r : Rect) : List Point :=
  let inset := min (Int.tdiv r.h 2) (Int.tdiv r.w 4)
  let right := r.x + r.w
  let bottom := r.y + r.h
  let cy := r.y + Int.tdiv r.h 2
  match g with
  | .leanRight => [⟨r.x + inset, r.y⟩, ⟨right, r.y⟩, ⟨right - inset, bottom⟩, ⟨r.x, bottom⟩]
  | .leanLeft => [⟨r.x, r.y⟩, ⟨right - inset, r.y⟩, ⟨right, bottom⟩, ⟨r.x + inset, bottom⟩]
  | .trapBottom => [⟨r.x + inset, r.y⟩, ⟨right - inset, r.y⟩, ⟨right, bottom⟩, ⟨r.x, bottom⟩]
  | .trapTop => [⟨r.x, r.y⟩, ⟨right, r.y⟩, ⟨right - inset, bottom⟩, ⟨r.x + inset, bottom⟩]
  | .odd => [⟨r.x, r.y⟩, ⟨right, r.y⟩, ⟨right, bottom⟩, ⟨r.x, bottom⟩, ⟨r.x + inset, cy⟩]
  | _ => []

private def polygonEdges (points : List Point) : List (Point × Point) :=
  match points with
  | [] => []
  | first :: _ => points.zip (points.tail ++ [first])

private def verticalEdgeIntersection (a b : Point) (x : Int) : Option Int :=
  if a.x = b.x then
    if x = a.x then some a.y else none
  else if x < min a.x b.x ∨ max a.x b.x < x then none
  else some (a.y + Int.fdiv ((b.y - a.y) * (x - a.x)) (b.x - a.x))

private def verticalPolygonPoint (points : List Point) (p : Point) (top : Bool) : Point :=
  let crossings := (polygonEdges points).filterMap fun edge =>
    verticalEdgeIntersection edge.1 edge.2 p.x
  match crossings with
  | [] => p
  | first :: rest =>
    let best := rest.foldl (fun acc y => if top then min acc y else max acc y) first
    ⟨p.x, best⟩

private def slantedVerticalPoint (g : PortGeometry) (r : Rect) (p adj : Point) : Point :=
  let top := p.y = r.y ∧ adj.y < p.y
  let bottom := p.y = r.y + r.h ∧ adj.y > p.y
  if top ∨ bottom then verticalPolygonPoint (slantedPolygonPoints g r) p top else p

private def slantedPoint (g : PortGeometry) (r : Rect) (p adj : Point) : Point :=
  if adj.x = p.x ∧ adj.y ≠ p.y then slantedVerticalPoint g r p adj
  else if adj.y = p.y ∧ adj.x ≠ p.x ∧ 0 < r.h then
    let t := p.y - r.y
    if 0 ≤ t ∧ t ≤ r.h then
      let inset := min (Int.tdiv r.h 2) (Int.tdiv r.w 4)
      let shifts : Option (Int × Int) :=
        match g with
        | .leanRight => some (Int.tdiv (inset * (r.h - t)) r.h, Int.tdiv (inset * t) r.h)
        | .leanLeft => some (Int.tdiv (inset * t) r.h, Int.tdiv (inset * (r.h - t)) r.h)
        | .trapBottom =>
          let s := Int.tdiv (inset * (r.h - t)) r.h
          some (s, s)
        | .trapTop =>
          let s := Int.tdiv (inset * t) r.h
          some (s, s)
        | .odd =>
          let Q := Int.tdiv r.h 2
          let k : Int := (p.y - (r.y + Q)).natAbs
          if 0 < Q ∧ k ≤ Q then some (Int.tdiv (inset * (Q - k)) Q, 0) else none
        | _ => none
      match shifts with
      | none => p
      | some (leftS, rightS) =>
        if p.x = r.x ∧ adj.x < p.x then ⟨r.x + leftS, p.y⟩
        else if p.x = r.x + r.w ∧ adj.x > p.x then ⟨r.x + r.w - rightS, p.y⟩
        else p
    else p
  else p

private def projectPoint (g : PortGeometry) (r : Rect) (p adj : Point) : Point :=
  if r.w < 2 ∨ r.h < 2 then p
  else
    match g with
    | .diamond => symmetricPoint true r p adj
    | .ellipse => symmetricPoint false r p adj
    | .cylinder => cylinderPoint r p adj
    | .stadium => stadiumPoint r p adj
    | .hexagon => hexagonPoint r p adj
    | .leanRight | .leanLeft | .trapBottom | .trapTop | .odd => slantedPoint g r p adj
    | .document => documentPoint r p adj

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
