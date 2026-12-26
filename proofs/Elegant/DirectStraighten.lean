import Elegant.Scene
import Elegant.Layered.LaneBands

set_option autoImplicit false

namespace Elegant.DirectStraighten

def withinLimitB (n : Int) : Bool :=
  decide (-COORD_LIMIT ≤ n ∧ n ≤ COORD_LIMIT)

def pointsBounded (pts : List Point) : Bool :=
  pts.all fun p => withinLimitB p.x && withinLimitB p.y

def isLayeredKind (kind : String) : Bool :=
  kind == "flowchart" || kind == "class" || kind == "requirement" ||
    kind == "er" || kind == "c4" || kind == "usecase" ||
    kind == "agentflow" || kind == "swimlane" || kind == "state"

def isRectNodeShape (m : Model) (id : String) : Bool :=
  match m.boxes.find? (fun b => b.id == id && b.role == .node) with
  | some b =>
    b.shape == "" || b.shape == "rect" || b.shape == "squareRect" ||
      b.shape == "roundedRect" || b.shape == "rounded"
  | none => false

def orthoMonotoneCollinear (a b c : Point) : Bool :=
  if a.x == b.x && b.x == c.x then
    decide ((a.y ≤ b.y ∧ b.y ≤ c.y) ∨ (a.y ≥ b.y ∧ b.y ≥ c.y))
  else if a.y == b.y && b.y == c.y then
    decide ((a.x ≤ b.x ∧ b.x ≤ c.x) ∨ (a.x ≥ b.x ∧ b.x ≥ c.x))
  else false

private def trimOrtho (p : Point) : List Point → List Point
  | b :: a :: rest =>
    if orthoMonotoneCollinear a b p then trimOrtho p (a :: rest)
    else b :: a :: rest
  | xs => xs

def simplifyOrtho (raw : List Point) : List Point :=
  (raw.foldl (fun acc p =>
    if acc.head? == some p then acc
    else p :: trimOrtho p acc) []).reverse

private def isOrthoPairs : List Point → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≠ b ∧ (a.x = b.x ∨ a.y = b.y)) && isOrthoPairs (b :: rest)

def isOrthoPolyline (pts : List Point) : Bool :=
  decide (2 ≤ pts.length) && isOrthoPairs pts

def dedupConsecutive (pts : List Point) : List Point :=
  pts.foldr (fun p ps => if ps.head? == some p then ps else p :: ps) []

def countOrthoBends (pts : List Point) : Nat :=
  let d := dedupConsecutive pts
  ((d.zip d.tail).zip d.tail.tail).foldl (fun k q =>
    let a := q.1.1
    let b := q.1.2
    let c := q.2
    let ux := b.x - a.x
    let uy := b.y - a.y
    let vx := c.x - b.x
    let vy := c.y - b.y
    if decide (ux * vy - uy * vx ≠ 0 ∨ ux * vx + uy * vy < 0) then k + 1 else k) 0

def manhattanLen (pts : List Point) : Int :=
  (pts.zip pts.tail).foldl (fun acc pair =>
    let a := pair.1
    let b := pair.2
    acc + ((b.x - a.x).natAbs : Int) + ((b.y - a.y).natAbs : Int)) 0

def onBoxBoundaryB (p : Point) (r : Rect) : Bool :=
  decide (r.x ≤ p.x ∧ p.x ≤ r.x + r.w ∧ r.y ≤ p.y ∧ p.y ≤ r.y + r.h ∧
    (p.x = r.x ∨ p.x = r.x + r.w ∨ p.y = r.y ∨ p.y = r.y + r.h))

def inRouteScopeB (d : LayoutDump) (fromId toId boxId : String) : Bool :=
  boxId == fromId || boxId == toId ||
    (d.ancestors fromId).contains boxId || (d.ancestors toId).contains boxId

def inflateRect64 (r : Rect) (pad : Int) : Option Rect :=
  let x := r.x - pad
  let y := r.y - pad
  let w := r.w + 2 * pad
  let h := r.h + 2 * pad
  if decide (w < 0 ∨ h < 0) || !withinLimitB x || !withinLimitB y ||
      !withinLimitB (x + w) || !withinLimitB (y + h) then
    none
  else
    some ⟨x, y, w, h⟩

def polylineHitsRectOpen (pts : List Point) (r : Rect) : Bool :=
  Polyline.hitsRectB pts r

def minSegRectGap (pts : List Point) (r : Rect) : Int :=
  let rx0 := r.x
  let ry0 := r.y
  let rx1 := rx0 + r.w
  let ry1 := ry0 + r.h
  (pts.zip pts.tail).foldl (fun best pair =>
    let a := pair.1
    let b := pair.2
    if a == b then best
    else
      let ax0 := min a.x b.x
      let ax1 := max a.x b.x
      let ay0 := min a.y b.y
      let ay1 := max a.y b.y
      let g := max 0 (max (ax0 - rx1) (max (rx0 - ax1) (max (ay0 - ry1) (ry0 - ay1))))
      min best g) COORD_LIMIT

def segsCollinearOverlap (a1 a2 b1 b2 : Point) : Bool :=
  if a1.y == a2.y && b1.y == b2.y && a1.y == b1.y then
    let lo := max (min a1.x a2.x) (min b1.x b2.x)
    let hi := min (max a1.x a2.x) (max b1.x b2.x)
    decide (lo < hi)
  else if a1.x == a2.x && b1.x == b2.x && a1.x == b1.x then
    let lo := max (min a1.y a2.y) (min b1.y b2.y)
    let hi := min (max a1.y a2.y) (max b1.y b2.y)
    decide (lo < hi)
  else false

def polylinesCollinearOverlap (p q : List Point) : Bool :=
  (p.zip p.tail).any fun pa =>
    pa.1 != pa.2 && (q.zip q.tail).any fun qa =>
      qa.1 != qa.2 && segsCollinearOverlap pa.1 pa.2 qa.1 qa.2

private def orientSign (p q r : Point) : Int :=
  let v := (q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x)
  if decide (v < 0) then -1 else if decide (0 < v) then 1 else 0

def segProperCross (a1 a2 b1 b2 : Point) : Bool :=
  decide (orientSign a1 a2 b1 * orientSign a1 a2 b2 = -1 ∧
    orientSign b1 b2 a1 * orientSign b1 b2 a2 = -1)

def polylineCrossCount (p q : List Point) : Int :=
  (p.zip p.tail).foldl (fun n pa =>
    if pa.1 == pa.2 then n
    else
      (q.zip q.tail).foldl (fun m qa =>
        if qa.1 != qa.2 && segProperCross pa.1 pa.2 qa.1 qa.2 then m + 1 else m) n) 0

def crossingsAgainstRoutes (routes : List Route) (idx : Nat) (pts : List Point) : Int :=
  routes.zipIdx.foldl (fun total pair =>
    if pair.2 == idx then total
    else total + polylineCrossCount pts pair.1.points) 0

def isRankX (d : Direction) : Bool :=
  d == .LR || d == .RL

def boxRankSpan (r : Rect) (rankIsX : Bool) : Int × Int :=
  if rankIsX then (r.x, r.x + r.w) else (r.y, r.y + r.h)

def boxCrossSpan (r : Rect) (rankIsX : Bool) : Int × Int :=
  if rankIsX then (r.y, r.y + r.h) else (r.x, r.x + r.w)

def boxRankFace (r : Rect) (rankIsX : Bool) (dir : Int) : Int :=
  let (lo, hi) := boxRankSpan r rankIsX
  if decide (0 < dir) then hi else lo

def makeRankCrossPoint (rankCoord crossCoord : Int) (rankIsX : Bool) : Option Point :=
  if !withinLimitB rankCoord || !withinLimitB crossCoord then none
  else if rankIsX then some ⟨rankCoord, crossCoord⟩
  else some ⟨crossCoord, rankCoord⟩

def retargetEdgeGroups (groups : List Group) (owner : String) (previous points : List Point) :
    List Group :=
  groups.map fun g =>
    if g.role == .edge && g.owner == owner then
      { g with items := g.items.map (Layered.LaneBands.replaceRouteItem previous points) }
    else g

def setListAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: setListAt xs i v

def edgeWireMatchesDump (s : Scene) (r : Route) : Bool :=
  match r.points.head?, r.points.getLast? with
  | some rf, some rl =>
    match s.items.find? (fun g => g.role == .edge && g.owner == r.id) with
    | none => true
    | some grp =>
      let edgeLine := grp.items.findSome? fun item =>
        match item with
        | .polyline pts _ paint => if paint.style == "edge" then some pts else none
        | _ => none
      match edgeLine with
      | none => true
      | some pts =>
        decide (2 ≤ pts.length) && pts.head? == some rf && pts.getLast? == some rl
  | _, _ => false

private def jogBoxesClear (s : Scene) (r : Route) (candPts : List Point) (gap : Int) : Bool :=
  let d := s.layoutDump
  match candPts.head?, candPts.getLast?,
      s.boxes.find? (fun b => b.id == r.fromId),
      s.boxes.find? (fun b => b.id == r.toId) with
  | some first, some last, some fb, some tb =>
    onBoxBoundaryB first fb.rect && onBoxBoundaryB last tb.rect &&
      !(fb.exclusive && polylineHitsRectOpen candPts fb.rect) &&
      !(tb.exclusive && polylineHitsRectOpen candPts tb.rect) &&
      s.boxes.all fun b =>
        if b.id == r.fromId || b.id == r.toId then true
        else
          let inScope := inRouteScopeB d r.fromId r.toId b.id
          if b.exclusive && !inScope then
            match inflateRect64 b.rect gap with
            | none => false
            | some padded => !polylineHitsRectOpen candPts padded
          else if b.role == "group" && !b.exclusive && !inScope then
            !polylineHitsRectOpen candPts b.rect
          else true
  | _, _, _, _ => false

private def jogHeadingsClear (s : Scene) (candPts : List Point) (gap : Int) : Bool :=
  s.items.all fun grp =>
    if grp.role != .group then true
    else
      grp.items.all fun item =>
        match item with
        | .text t =>
          if decide (0 < t.rect.w ∧ 0 < t.rect.h) then
            match inflateRect64 t.rect gap with
            | none => false
            | some padded => !polylineHitsRectOpen candPts padded
          else true
        | _ => true

private def jogLabelsClear (s : Scene) (owner : String) (oldPts candPts : List Point)
    (gap : Int) : Bool :=
  s.labels.all fun l =>
    if decide (l.rect.w ≤ 0 ∨ l.rect.h ≤ 0) then true
    else
      match inflateRect64 l.rect gap with
      | none => false
      | some padded =>
        !polylineHitsRectOpen candPts padded &&
          (if l.owner == owner then
            decide (minSegRectGap candPts l.rect ≤ max gap (minSegRectGap oldPts l.rect))
          else true)

private def jogRoutesClear (routes : List Route) (idx : Nat) (oldPts candPts : List Point) : Bool :=
  let noNewOverlap := routes.zipIdx.all fun pair =>
    if pair.2 == idx then true
    else
      !(polylinesCollinearOverlap candPts pair.1.points &&
        !polylinesCollinearOverlap oldPts pair.1.points)
  noNewOverlap &&
    decide (crossingsAgainstRoutes routes idx candPts ≤ crossingsAgainstRoutes routes idx oldPts)

private def jogCandidateOK (s : Scene) (idx : Nat) (r : Route) (oldPts candPts : List Point)
    (gap : Int) : Bool :=
  isOrthoPolyline candPts && pointsBounded candPts &&
    decide (countOrthoBends candPts < countOrthoBends oldPts) &&
    decide (manhattanLen candPts ≤ manhattanLen oldPts) &&
    jogBoxesClear s r candPts gap &&
    jogHeadingsClear s candPts gap &&
    jogLabelsClear s r.id oldPts candPts gap &&
    jogRoutesClear s.routes idx oldPts candPts

private def uJogCandidatesAt (m : Model) (r : Route) (cur : List Point) (k : Nat) :
    List (List Point) :=
  match cur.drop k with
  | p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: suffix =>
    let prefixPts := cur.take k
    let interior := decide (1 ≤ k ∧ k + 5 < cur.length - 1)
    let cands1 :=
      if interior then
        if p0.y == p1.y && p1.x == p2.x && p2.y == p3.y && p3.x == p4.x &&
            p4.y == p5.y && p1.y == p4.y then
          [simplifyOrtho (prefixPts ++ [⟨p0.x, p2.y⟩, ⟨p5.x, p2.y⟩] ++ suffix)]
        else if p0.x == p1.x && p1.y == p2.y && p2.x == p3.x && p3.y == p4.y &&
            p4.x == p5.x && p1.x == p4.x then
          [simplifyOrtho (prefixPts ++ [⟨p2.x, p0.y⟩, ⟨p2.x, p5.y⟩] ++ suffix)]
        else []
      else []
    let headOK := decide (0 < k) || isRectNodeShape m r.fromId
    let tailOK := decide (k + 5 < cur.length - 1) || isRectNodeShape m r.toId
    let flatH := p0.y == p1.y && p1.x == p2.x && p2.y == p3.y &&
      p3.x == p4.x && p4.y == p5.y && p0.y == p5.y
    let flatV := p0.x == p1.x && p1.y == p2.y && p2.x == p3.x &&
      p3.y == p4.y && p4.x == p5.x && p0.x == p5.x
    let cands2 :=
      if headOK && tailOK && (flatH || flatV) then
        [simplifyOrtho (prefixPts ++ [p0, p5] ++ suffix)]
      else []
    cands1 ++ cands2
  | _ => []

private def tryCollapseOneUJog (m : Model) (s : Scene) (idx : Nat) (r : Route)
    (cur : List Point) (gap : Int) : Option (List Point) :=
  (List.range cur.length).findSome? fun k =>
    (uJogCandidatesAt m r cur k).find? fun cand => jogCandidateOK s idx r cur cand gap

private def collapseUJogLoop (m : Model) (s : Scene) (idx : Nat) (r : Route)
    (gap : Int) : Nat → List Point → List Point
  | 0, cur => cur
  | fuel + 1, cur =>
    match tryCollapseOneUJog m s idx r cur gap with
    | none => cur
    | some next => collapseUJogLoop m s idx r gap fuel next

private def endpointFree (routes : List Route) (idx : Nat) (pt : Point) : Bool :=
  routes.zipIdx.all fun pair =>
    pair.2 == idx || (pair.1.points.head? != some pt && pair.1.points.getLast? != some pt)

private def slidRectEndpoint (fb : Rect) (p0 p1 p2 : Point) (gap : Int) : Option Point :=
  if p0.y == p1.y && p1.x == p2.x && (p0.x == fb.x || p0.x == fb.x + fb.w) &&
      decide (fb.y + gap ≤ p2.y ∧ p2.y ≤ fb.y + fb.h - gap) then
    some ⟨p0.x, p2.y⟩
  else if p0.x == p1.x && p1.y == p2.y && (p0.y == fb.y || p0.y == fb.y + fb.h) &&
      decide (fb.x + gap ≤ p2.x ∧ p2.x ≤ fb.x + fb.w - gap) then
    some ⟨p2.x, p0.y⟩
  else none

private def slideRectStartStub (m : Model) (s : Scene) (idx : Nat) (r : Route)
    (cur : List Point) (gap : Int) : List Point :=
  if decide (cur.length < 4) || !isRectNodeShape m r.fromId then cur
  else
    match s.boxes.find? (fun b => b.id == r.fromId && b.role == "node"), cur with
    | some fb, p0 :: p1 :: p2 :: rest =>
      match slidRectEndpoint fb.rect p0 p1 p2 gap with
      | some head =>
        if endpointFree s.routes idx head then
          let cand := simplifyOrtho (head :: p2 :: rest)
          if jogCandidateOK s idx r cur cand gap then cand else cur
        else cur
      | none => cur
    | _, _ => cur

private def slideRectEndStub (m : Model) (s : Scene) (idx : Nat) (r : Route)
    (cur : List Point) (gap : Int) : List Point :=
  if decide (cur.length < 4) || !isRectNodeShape m r.toId then cur
  else
    match s.boxes.find? (fun b => b.id == r.toId && b.role == "node"), cur.reverse with
    | some tb, p0 :: p1 :: p2 :: revPrefix =>
      match slidRectEndpoint tb.rect p0 p1 p2 gap with
      | some tail =>
        if endpointFree s.routes idx tail then
          let cand := simplifyOrtho ((p2 :: revPrefix).reverse ++ [tail])
          if jogCandidateOK s idx r cur cand gap then cand else cur
        else cur
      | none => cur
    | _, _ => cur

def straightenOne (m : Model) (s : Scene) (idx : Nat) (r : Route) : Option (List Point) :=
  if s.profile != .vector || !isLayeredKind m.kind then none
  else if !r.orthogonal || r.fromId == r.toId || decide (r.points.length < 4) ||
      !edgeWireMatchesDump s r then none
  else
    let origBends := countOrthoBends r.points
    if origBends == 0 then none
    else
      let gap : Int := 256
      let cur0 := simplifyOrtho r.points
      let cur1 := collapseUJogLoop m s idx r gap (cur0.length + 1) cur0
      let cur2 := slideRectStartStub m s idx r cur1 gap
      let cur3 := slideRectEndStub m s idx r cur2 gap
      if decide (countOrthoBends cur3 < origBends) then some cur3
      else none

end Elegant.DirectStraighten
