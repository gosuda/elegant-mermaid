import Elegant.DirectStraighten
import Elegant.Kinds.FlowchartFeedback

set_option autoImplicit false

namespace Elegant
namespace Kinds
namespace State

private def stateSlot : Int := 768
private def stateGap : Int := 256

private def isRouteOwner (m : Model) (owner : String) : Bool :=
  m.routes.any fun r => r.id == owner

private def hasRepeatedStateTransitionCaptions (m : Model) : Bool :=
  let texts := (m.labels.filter fun l => l.text != "" && isRouteOwner m l.owner).map (·.text)
  texts.any fun t => decide (2 ≤ (texts.filter (· == t)).length)

private structure ReturnLane where
  routeIdx : Nat
  oldLane : Int
  ct : Int
  sourceCross : Int
  spanLen : Int
  labelWidth : Int

private def outerLaneSegment (pts : List Point) (rankIsX : Bool) (maxBoxCross : Int) :
    Option (Int × Int) :=
  let (laneCross, ct) := (pts.zip pts.tail).foldl (fun acc seg =>
    let a := seg.1
    let b := seg.2
    let found : Option (Int × Int) :=
      if rankIsX && a.y == b.y && a.x != b.x then some (a.y, b.x)
      else if !rankIsX && a.x == b.x && a.y != b.y then some (a.x, b.y)
      else none
    match found with
    | some (sc, r1) =>
      if decide (maxBoxCross < sc ∧ acc.1 < sc) then (sc, r1) else acc
    | none => acc) (-1, 0)
  if decide (maxBoxCross < laneCross) then some (laneCross, ct) else none

private def collectReturnLanes (s : Scene) (rankIsX : Bool) (maxBoxCross : Int) :
    List ReturnLane :=
  s.routes.zipIdx.filterMap fun pair =>
    let r := pair.1
    let idx := pair.2
    if !r.orthogonal || r.fromId == r.toId || decide (r.points.length < 5) then none
    else
      let pts := DirectStraighten.simplifyOrtho r.points
      if decide (pts.length < 5) then none
      else
        match outerLaneSegment pts rankIsX maxBoxCross,
            s.boxes.find? (fun b => b.id == r.fromId),
            s.boxes.find? (fun b => b.id == r.toId),
            pts.head? with
        | some (laneCross, ct), some fb, some tb, some p0 =>
          let (fLo, fHi) := DirectStraighten.boxRankSpan fb.rect rankIsX
          let (tLo, tHi) := DirectStraighten.boxRankSpan tb.rect rankIsX
          let spanLen := max fHi tHi - min fLo tLo
          let srcCross := if rankIsX then p0.y else p0.x
          let lw := s.labels.foldl (fun best l =>
            if l.owner == r.id then
              let (cLo, cHi) := DirectStraighten.boxCrossSpan l.rect rankIsX
              max best (cHi - cLo)
            else best) 0
          some ⟨idx, laneCross, ct, srcCross, spanLen, lw⟩
        | _, _, _, _ => none

private def moveFirstTextInItems (before after : Rect) : List Primitive → List Primitive × Bool
  | [] => ([], false)
  | .text t :: rest =>
    if t.rect == before then (.text { t with rect := after } :: rest, true)
    else
      let (rest', moved) := moveFirstTextInItems before after rest
      (.text t :: rest', moved)
  | item :: rest =>
    let (rest', moved) := moveFirstTextInItems before after rest
    (item :: rest', moved)

private def moveOneCaption (owner : String) (before after : Rect) : List Group → List Group
  | [] => []
  | g :: gs =>
    if g.owner != owner then g :: moveOneCaption owner before after gs
    else
      let (items', moved) := moveFirstTextInItems before after g.items
      if moved then { g with items := items' } :: gs
      else g :: moveOneCaption owner before after gs

private def shiftOwnedLabels (routeId : String) (delta : Int) (rankIsX : Bool)
    (labels : List SceneLabel) (items : List Group) : Option (List SceneLabel × List Group) :=
  if delta == 0 then some (labels, items)
  else
    labels.foldlM (m := Option) (fun (acc : List SceneLabel × List Group) (l : SceneLabel) =>
      let (revLabels, curItems) := acc
      if l.owner != routeId then some (l :: revLabels, curItems)
      else
        let before := l.rect
        if rankIsX then
          let nextY := before.y + delta
          if !DirectStraighten.withinLimitB nextY ||
              !DirectStraighten.withinLimitB (nextY + before.h) then none
          else
            let after := { before with y := nextY }
            some ({ l with rect := after } :: revLabels,
              moveOneCaption l.owner before after curItems)
        else
          let nextX := before.x + delta
          if !DirectStraighten.withinLimitB nextX ||
              !DirectStraighten.withinLimitB (nextX + before.w) then none
          else
            let after := { before with x := nextX }
            some ({ l with rect := after } :: revLabels,
              moveOneCaption l.owner before after curItems)) (([] : List SceneLabel), items)
    |>.map fun (res : List SceneLabel × List Group) => (res.1.reverse, res.2)

private def stateReturnCandClear (s : Scene) (r : Route) (pts : List Point) : Bool :=
  if !DirectStraighten.isOrthoPolyline pts || !DirectStraighten.pointsBounded pts then false
  else
    let d := s.layoutDump
    match pts.head?, pts.getLast?,
        s.boxes.find? (fun b => b.id == r.fromId),
        s.boxes.find? (fun b => b.id == r.toId) with
    | some first, some last, some fb, some tb =>
      DirectStraighten.onBoxBoundaryB first fb.rect &&
        DirectStraighten.onBoxBoundaryB last tb.rect &&
        (s.boxes.all fun b =>
          let inScope := DirectStraighten.inRouteScopeB d r.fromId r.toId b.id
          if (b.exclusive || b.role == "group") && !inScope then
            !DirectStraighten.polylineHitsRectOpen pts b.rect
          else true) &&
        (s.labels.all fun l =>
          if decide (l.rect.w ≤ 0 ∨ l.rect.h ≤ 0) then true
          else
            match DirectStraighten.inflateRect64 l.rect stateGap with
            | none => false
            | some padded => !DirectStraighten.polylineHitsRectOpen pts padded)
    | _, _, _, _ => false

private def stateFacingGroupTarget (s : Scene) (r : Route) (shifted : List Point)
    (gRect : Rect) (laneCross ct : Int) (rankIsX : Bool) : Option (List Point) :=
  if decide (shifted.length < 4) then none
  else
    match shifted with
    | p0 :: p1 :: _ =>
      let (gCrossLo, gCrossHi) := DirectStraighten.boxCrossSpan gRect rankIsX
      let (gRankLo, gRankHi) := DirectStraighten.boxRankSpan gRect rankIsX
      let cs := if rankIsX then p1.x else p1.y
      match DirectStraighten.makeRankCrossPoint cs laneCross rankIsX with
      | none => none
      | some laneStart =>
        let directCand : Option (List Point) :=
          if decide (gRankLo ≤ ct ∧ ct ≤ gRankHi) then
            match DirectStraighten.makeRankCrossPoint ct laneCross rankIsX,
                DirectStraighten.makeRankCrossPoint ct gCrossHi rankIsX with
            | some laneEnd, some targetPt =>
              let cand := DirectStraighten.simplifyOrtho [p0, p1, laneStart, laneEnd, targetPt]
              if stateReturnCandClear s r cand then some cand else none
            | _, _ => none
          else none
        match directCand with
        | some cand => some cand
        | none =>
          let rawPort := max (gCrossLo + stateSlot) (gCrossHi - stateSlot)
          let portCross :=
            if decide (gCrossHi < rawPort) then Int.tdiv (gCrossLo + gCrossHi) 2 else rawPort
          let tries : List Int :=
            [gRankLo - stateSlot, gRankLo - Int.tdiv stateSlot 2, gRankHi + Int.tdiv stateSlot 2]
          tries.findSome? fun outsideRank =>
            let faceRank := if decide (gRankHi < outsideRank) then gRankHi else gRankLo
            match DirectStraighten.makeRankCrossPoint outsideRank laneCross rankIsX,
                DirectStraighten.makeRankCrossPoint outsideRank portCross rankIsX,
                DirectStraighten.makeRankCrossPoint faceRank portCross rankIsX with
            | some p2, some p3, some p4 =>
              let cand := DirectStraighten.simplifyOrtho [p0, p1, laneStart, p2, p3, p4]
              if stateReturnCandClear s r cand then some cand else none
            | _, _, _ => none
    | _ => none

private def applyReturnLanes (s : Scene) (lanes : List ReturnLane)
    (baseLane : Int) (rankIsX : Bool) : Option Scene :=
  lanes.foldlM (m := Option) (fun (acc : Scene × Int) (entry : ReturnLane) =>
    let (curTrial, offset) := acc
    let newLane := baseLane + offset
    let nextOffset := offset + 2 * stateSlot + entry.labelWidth
    let delta := newLane - entry.oldLane
    match curTrial.routes[entry.routeIdx]? with
    | none => some (curTrial, nextOffset)
    | some r =>
      match shiftOwnedLabels r.id delta rankIsX curTrial.labels curTrial.items with
      | none => none
      | some (nextLabels, nextItems0) =>
        if !DirectStraighten.withinLimitB newLane then none
        else
          let midTrial := { curTrial with labels := nextLabels, items := nextItems0 }
          let pts := DirectStraighten.simplifyOrtho r.points
          let shifted := pts.map fun (p : Point) =>
            if rankIsX && p.y == entry.oldLane then { p with y := newLane }
            else if !rankIsX && p.x == entry.oldLane then { p with x := newLane }
            else p
          let basePts := DirectStraighten.simplifyOrtho shifted
          let bestPts :=
            match midTrial.boxes.find? (fun b => b.id == r.toId && b.role == "group") with
            | some gb =>
              (stateFacingGroupTarget midTrial r basePts gb.rect newLane entry.ct rankIsX).getD basePts
            | none => basePts
          let nextRoutes := DirectStraighten.setListAt midTrial.routes entry.routeIdx
            { r with points := bestPts }
          let nextItems := DirectStraighten.retargetEdgeGroups midTrial.items r.id
            r.points bestPts
          some ({ midTrial with routes := nextRoutes, items := nextItems }, nextOffset))
    (s, 0)
  |>.map fun (x : Scene × Int) => x.1

def refineStateGroupBoundaries (m : Model) (s : Scene) : Scene :=
  if m.options.profile != .vector || decide (s.options.thoroughness ≤ 1) ||
      !hasRepeatedStateTransitionCaptions m then s
  else
    let beforeCross := Flowchart.crossingCount s
    if !Validator.check s.layoutDump || !(wellFormedReason s.layoutDump).isNone ||
        beforeCross == 0 then s
    else
      let rankIsX := DirectStraighten.isRankX s.options.direction
      let hasGroup := s.boxes.any fun b => b.role == "group"
      if !hasGroup then s
      else
        let maxBoxCross := s.boxes.foldl (fun acc b =>
          let (_, hi) := DirectStraighten.boxCrossSpan b.rect rankIsX
          max acc hi) 0
        let rawLanes := collectReturnLanes s rankIsX maxBoxCross
        match rawLanes with
        | [] => s
        | l0 :: rest =>
          let baseLane := rest.foldl (fun acc l => min acc l.oldLane) l0.oldLane
          let sortedLanes := rawLanes.mergeSort fun a b =>
            decide (a.spanLen < b.spanLen ∨
              (a.spanLen = b.spanLen ∧
                (b.sourceCross < a.sourceCross ∨
                  (b.sourceCross = a.sourceCross ∧ a.routeIdx ≤ b.routeIdx))))
          match applyReturnLanes s sortedLanes baseLane rankIsX with
          | none => s
          | some trial0 =>
            let maxX1 := trial0.labels.foldl
              (fun acc l => max acc (l.rect.x + l.rect.w + stateSlot)) trial0.canvas.w
            let maxY1 := trial0.labels.foldl
              (fun acc l => max acc (l.rect.y + l.rect.h + stateSlot)) trial0.canvas.h
            let maxX := trial0.routes.foldl (fun acc r =>
              r.points.foldl (fun mx p => max mx (p.x + stateSlot)) acc) maxX1
            let maxY := trial0.routes.foldl (fun acc r =>
              r.points.foldl (fun my p => max my (p.y + stateSlot)) acc) maxY1
            if !DirectStraighten.withinLimitB maxX || !DirectStraighten.withinLimitB maxY then s
            else
              let trial := { trial0 with canvas := ⟨maxX, maxY⟩ }
              if Validator.check trial.layoutDump &&
                  (wellFormedReason trial.layoutDump).isNone &&
                  Flowchart.feedbackImproves s trial beforeCross then
                trial
              else s

end State
end Kinds
end Elegant
