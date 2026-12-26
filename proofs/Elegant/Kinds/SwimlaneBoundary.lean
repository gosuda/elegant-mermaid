import Elegant.DirectStraighten
import Elegant.Layered.LaneEnds

set_option autoImplicit false

namespace Elegant
namespace Kinds
namespace Swimlane

private def swimlaneMeanNodeExtent (boxes : List Box) : Int :=
  let (nodes, sum) := boxes.foldl (fun acc b =>
    if b.role == "node" then
      (acc.1 + 1, acc.2 + Int.tdiv (b.rect.w + b.rect.h) 2)
    else acc) ((0 : Int), (0 : Int))
  if nodes == 0 then 1024
  else max 1 (Int.tdiv sum nodes)

private def rangeStep (cur hi step : Int) : Nat → List Int
  | 0 => []
  | fuel + 1 =>
    if decide (cur < hi ∧ 0 < step) then cur :: rangeStep (cur + step) hi step fuel
    else []

private def boundarySlotGrid (obs : List Layered.LaneBands.Obstacle)
    (reserved : List Layered.LaneBands.Reservation) (inflate slot : Int)
    (entry exit : Layered.LaneBands.GridPoint) : Layered.LaneBands.RouteGrid :=
  let g0 := Layered.LaneBands.routeGrid obs reserved inflate entry exit
  let loR := min entry.rank exit.rank
  let hiR := max entry.rank exit.rank
  let extraRank :=
    if decide (2 * slot < hiR - loR) then
      let step := max slot (Int.tdiv (hiR - loR) 12)
      rangeStep (loR + step) hiR step 32
    else []
  let loC := min entry.cross exit.cross
  let hiC := max entry.cross exit.cross
  let extraCross :=
    if decide (2 * slot < hiC - loC) then
      let step := max slot (Int.tdiv (hiC - loC) 12)
      rangeStep (loC + step) hiC step 32
    else []
  { g0 with
    cross := Layered.LaneBands.sortedCoordinates (g0.cross.toList ++ extraCross)
    rank := Layered.LaneBands.sortedCoordinates (g0.rank.toList ++ extraRank) }

private def swimlaneSharesEnd (a b : Route) : Bool :=
  a.fromId == b.fromId || a.fromId == b.toId || a.toId == b.fromId || a.toId == b.toId

private def buildBoundaryReservations (axis : Layered.LaneBands.Axis) (routes : List Route)
    (idx : Nat) (r : Route) : List Layered.LaneBands.Reservation :=
  routes.zipIdx.flatMap fun pair =>
    let other := pair.1
    let j := pair.2
    if j == idx then []
    else
      let shared := swimlaneSharesEnd r other
      (other.points.zip other.points.tail).filterMap fun seg =>
        let ga := axis.grid seg.1
        let gb := axis.grid seg.2
        if ga == gb || (ga.rank != gb.rank && ga.cross != gb.cross) then none
        else some ⟨ga, gb, .vector, !shared⟩

private def swimlaneCandHardClear (s : Scene) (r : Route) (pts : List Point)
    (grid : Layered.LaneBands.RouteGrid) (axis : Layered.LaneBands.Axis) : Bool :=
  if !DirectStraighten.isOrthoPolyline pts || !DirectStraighten.pointsBounded pts then false
  else if !Layered.LaneBands.clearPolyline grid axis pts then false
  else
    let d := s.layoutDump
    s.boxes.all fun b =>
      if !b.exclusive || b.id == r.fromId || b.id == r.toId ||
          DirectStraighten.inRouteScopeB d r.fromId r.toId b.id then true
      else !DirectStraighten.polylineHitsRectOpen pts b.rect

private def topLaneOf (boxes : List ModelBox) (id : String) : Option String :=
  match Layered.LaneBands.laneOf boxes id with
  | some (found, true) => some found
  | _ => none

private def rerouteOneBoundary (m : Model) (axis : Layered.LaneBands.Axis)
    (baseObstacles : List Layered.LaneBands.Obstacle)
    (slot gutter bendWeight crossWeight : Int)
    (state : Scene × Bool) (idx : Nat) : Scene × Bool :=
  let (trial, changed) := state
  match trial.routes[idx]? with
  | none => state
  | some r =>
    if !r.orthogonal || r.fromId == r.toId || decide (r.points.length < 4) then state
    else
      let fLane := topLaneOf m.boxes r.fromId
      let tLane := topLaneOf m.boxes r.toId
      if (fLane.isSome && fLane == tLane) || (fLane.isNone && tLane.isNone) then state
      else
        let curCross := DirectStraighten.crossingsAgainstRoutes trial.routes idx r.points
        let curBends := DirectStraighten.countOrthoBends r.points
        if curCross == 0 && decide (curBends ≤ 2) then state
        else
          match trial.boxes.find? (fun b => b.id == r.fromId),
              trial.boxes.find? (fun b => b.id == r.toId),
              r.points.head?, r.points.getLast? with
          | some fb, some tb, some p, some q =>
            let sp := axis.grid p
            let tp := axis.grid q
            let leaveDir := Layered.LaneBands.outward axis fb.rect sp.rank
            let enterDir := Layered.LaneBands.outward axis tb.rect tp.rank
            let entry : Layered.LaneBands.GridPoint := ⟨sp.cross, sp.rank + leaveDir * slot⟩
            let exit : Layered.LaneBands.GridPoint := ⟨tp.cross, tp.rank + enterDir * slot⟩
            let startMove : Nat := if decide (leaveDir < 0) then 3 else 2
            let endMove : Nat := if decide (enterDir < 0) then 2 else 3
            let ends : Layered.LaneBands.RouteEnds := ⟨p, q, entry, exit, startMove, endMove⟩
            let reserved := buildBoundaryReservations axis trial.routes idx r
            let curScore := curCross * crossWeight +
              (curBends : Int) * bendWeight + DirectStraighten.manhattanLen r.points
            let (bestPtsOpt, _, _) := ([gutter, 2 * gutter, 0] : List Int).foldl
              (fun best inflate =>
                let (bPts, bCross, bScore) := best
                let grid := boundarySlotGrid baseObstacles reserved inflate slot entry exit
                let startV := grid.vertex entry
                let goalV := grid.vertex exit
                let found := Layered.LaneBands.searchGrid grid goalV endMove bendWeight
                  (List.range (grid.cross.size * grid.rank.size * 4))
                  ⟨[⟨startV * 4 + startMove, 0, [startV]⟩], none⟩
                match found with
                | none => best
                | some node =>
                  if node.path.isEmpty then best
                  else
                    match Layered.LaneBands.routePolyline axis grid ends node.path with
                    | .error _ => best
                    | .ok cand =>
                      if !swimlaneCandHardClear trial r cand grid axis then best
                      else
                        let cCross := DirectStraighten.crossingsAgainstRoutes trial.routes idx cand
                        let cBends := DirectStraighten.countOrthoBends cand
                        let cScore := cCross * crossWeight +
                          (cBends : Int) * bendWeight + DirectStraighten.manhattanLen cand
                        if decide (cCross ≤ bCross ∧ cScore < bScore) then
                          (some cand, cCross, cScore)
                        else best)
              ((none : Option (List Point)), curCross, curScore)
            match bestPtsOpt with
            | none => state
            | some bestPts =>
              let nextRoutes := DirectStraighten.setListAt trial.routes idx
                { r with points := bestPts }
              let nextItems := DirectStraighten.retargetEdgeGroups trial.items r.id
                r.points bestPts
              ({ trial with routes := nextRoutes, items := nextItems }, true)
          | _, _, _, _ => state

private def swimlaneRouteTotals (routes : List Route) : Int × Nat × Int :=
  routes.zipIdx.foldl (fun acc pair =>
    let r := pair.1
    let i := pair.2
    let bends := acc.2.1 + DirectStraighten.countOrthoBends r.points
    let len := acc.2.2 + DirectStraighten.manhattanLen r.points
    let cross := (routes.take i).foldl (fun c prev =>
      c + DirectStraighten.polylineCrossCount r.points prev.points) acc.1
    (cross, bends, len)) (0, 0, 0)

def shortenBoundaries (m : Model) (s : Scene) : Scene :=
  let slot := LayoutConst.slot.get .vector
  if s.options.profile != .vector || decide (slot ≤ 0) then s
  else
    let gutter := max 1 (Int.tdiv slot 3)
    let meanExtent := swimlaneMeanNodeExtent s.boxes
    let bendWeight := 2 * meanExtent
    let crossWeight := 10 * bendWeight
    let axis := Layered.LaneBands.Axis.ofDirection s.options.direction
    let boxObs := s.boxes.filterMap fun b =>
      if b.exclusive then some (Layered.LaneBands.obstacleOf axis b.rect) else none
    let headObs := Layered.LaneBands.headingObstacles axis s gutter
    let labelObs := s.labels.filterMap fun l =>
      if decide (0 < l.rect.w ∧ 0 < l.rect.h) then
        some (Layered.LaneBands.textObstacle axis l.rect gutter)
      else none
    let baseObstacles := boxObs ++ headObs ++ labelObs
    let indices := List.range s.routes.length
    let st1 := indices.foldl
      (rerouteOneBoundary m axis baseObstacles slot gutter bendWeight crossWeight) (s, false)
    let (trial, changed) := indices.foldl
      (rerouteOneBoundary m axis baseObstacles slot gutter bendWeight crossWeight) st1
    if !changed then s
    else
      let (bCross, bBends, bLen) := swimlaneRouteTotals s.routes
      let (aCross, aBends, aLen) := swimlaneRouteTotals trial.routes
      let bScore := bCross * crossWeight + (bBends : Int) * bendWeight + bLen
      let aScore := aCross * crossWeight + (aBends : Int) * bendWeight + aLen
      if Validator.check trial.layoutDump = true ∧
          (aCross < bCross ∨ (aCross = bCross ∧ aScore < bScore)) then
        trial
      else s

theorem shortenBoundaries_valid (m : Model) (s : Scene) (h : HardConstraints s.layoutDump) :
    HardConstraints (shortenBoundaries m s).layoutDump := by
  unfold shortenBoundaries
  split
  · exact h
  · dsimp only
    split
    · exact h
    · dsimp only
      split
      · rename_i hc
        exact (Validator.check_iff _).mp hc.1
      · exact h

end Swimlane
end Kinds
end Elegant
