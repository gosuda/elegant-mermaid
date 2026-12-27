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
  let best : Int × Int := (pts.zip pts.tail).foldl
    (fun (acc : Int × Int) (seg : Point × Point) =>
      let a := seg.1
      let b := seg.2
      let found : Option (Int × Int) :=
        if rankIsX && a.y == b.y && a.x != b.x then some (a.y, b.x)
        else if !rankIsX && a.x == b.x && a.y != b.y then some (a.x, b.y)
        else none
      match found with
      | some (sc, r1) =>
        if decide (maxBoxCross < sc ∧ acc.1 < sc) then (sc, r1) else acc
      | none => acc)
    ((-1 : Int), (0 : Int))
  if decide (maxBoxCross < best.1) then some best else none

private def collectReturnLanes (s : Scene) (rankIsX : Bool) (maxBoxCross : Int) :
    List ReturnLane :=
  s.routes.zipIdx.filterMap fun (pair : Route × Nat) =>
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
          let fSpan := DirectStraighten.boxRankSpan fb.rect rankIsX
          let tSpan := DirectStraighten.boxRankSpan tb.rect rankIsX
          let spanLen := max fSpan.2 tSpan.2 - min fSpan.1 tSpan.1
          let srcCross := if rankIsX then p0.y else p0.x
          let lw := s.labels.foldl (fun (best : Int) (l : SceneLabel) =>
            if l.owner == r.id then
              let cSpan := DirectStraighten.boxCrossSpan l.rect rankIsX
              max best (cSpan.2 - cSpan.1)
            else best) (0 : Int)
          some ⟨idx, laneCross, ct, srcCross, spanLen, lw⟩
        | _, _, _, _ => none

private def moveFirstTextInItems (before after : Rect) : List Primitive → List Primitive × Bool
  | [] => ([], false)
  | .text t :: rest =>
    if t.rect == before then (.text { t with rect := after } :: rest, true)
    else
      let sub := moveFirstTextInItems before after rest
      (.text t :: sub.1, sub.2)
  | item :: rest =>
    let sub := moveFirstTextInItems before after rest
    (item :: sub.1, sub.2)

private def moveOneCaption (owner : String) (before after : Rect) : List Group → List Group
  | [] => []
  | g :: gs =>
    if g.owner != owner then g :: moveOneCaption owner before after gs
    else
      let sub := moveFirstTextInItems before after g.items
      if sub.2 then { g with items := sub.1 } :: gs
      else g :: moveOneCaption owner before after gs

private def shiftOwnedLabelsWalk (routeId : String) (delta : Int) (rankIsX : Bool) :
    List SceneLabel → List Group → Option (List SceneLabel × List Group)
  | [], curItems => some ([], curItems)
  | l :: rest, curItems =>
    if l.owner != routeId then
      match shiftOwnedLabelsWalk routeId delta rankIsX rest curItems with
      | none => none
      | some (restLabels, finalItems) => some (l :: restLabels, finalItems)
    else
      let before := l.rect
      if rankIsX then
        let nextY := before.y + delta
        if !DirectStraighten.withinLimitB nextY ||
            !DirectStraighten.withinLimitB (nextY + before.h) then none
        else
          let after : Rect := { before with y := nextY }
          let nextItems := moveOneCaption l.owner before after curItems
          match shiftOwnedLabelsWalk routeId delta rankIsX rest nextItems with
          | none => none
          | some (restLabels, finalItems) =>
            some ({ l with rect := after } :: restLabels, finalItems)
      else
        let nextX := before.x + delta
        if !DirectStraighten.withinLimitB nextX ||
            !DirectStraighten.withinLimitB (nextX + before.w) then none
        else
          let after : Rect := { before with x := nextX }
          let nextItems := moveOneCaption l.owner before after curItems
          match shiftOwnedLabelsWalk routeId delta rankIsX rest nextItems with
          | none => none
          | some (restLabels, finalItems) =>
            some ({ l with rect := after } :: restLabels, finalItems)

private def shiftOwnedLabels (routeId : String) (delta : Int) (rankIsX : Bool)
    (labels : List SceneLabel) (items : List Group) : Option (List SceneLabel × List Group) :=
  if delta == 0 then some (labels, items)
  else shiftOwnedLabelsWalk routeId delta rankIsX labels items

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
      let gCross := DirectStraighten.boxCrossSpan gRect rankIsX
      let gCrossLo := gCross.1
      let gCrossHi := gCross.2
      let gRank := DirectStraighten.boxRankSpan gRect rankIsX
      let gRankLo := gRank.1
      let gRankHi := gRank.2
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
          tries.findSome? fun (outsideRank : Int) =>
            let faceRank := if decide (gRankHi < outsideRank) then gRankHi else gRankLo
            match DirectStraighten.makeRankCrossPoint outsideRank laneCross rankIsX,
                DirectStraighten.makeRankCrossPoint outsideRank portCross rankIsX,
                DirectStraighten.makeRankCrossPoint faceRank portCross rankIsX with
            | some p2, some p3, some p4 =>
              let cand := DirectStraighten.simplifyOrtho [p0, p1, laneStart, p2, p3, p4]
              if stateReturnCandClear s r cand then some cand else none
            | _, _, _ => none
    | _ => none

private def applyReturnLanesWalk (curTrial : Scene) (baseLane offset : Int) (rankIsX : Bool) :
    List ReturnLane → Option Scene
  | [] => some curTrial
  | entry :: rest =>
    let newLane := baseLane + offset
    let nextOffset := offset + 2 * stateSlot + entry.labelWidth
    let delta := newLane - entry.oldLane
    match curTrial.routes[entry.routeIdx]? with
    | none => applyReturnLanesWalk curTrial baseLane nextOffset rankIsX rest
    | some r =>
      match shiftOwnedLabels r.id delta rankIsX curTrial.labels curTrial.items with
      | none => none
      | some (nextLabels, nextItems0) =>
        if !DirectStraighten.withinLimitB newLane then none
        else
          let midTrial : Scene := { curTrial with labels := nextLabels, items := nextItems0 }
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
          applyReturnLanesWalk { midTrial with routes := nextRoutes, items := nextItems }
            baseLane nextOffset rankIsX rest

private def routesClearOfCaptions (s : Scene) : Bool :=
  s.labels.all fun (l : SceneLabel) =>
    if decide (l.rect.w ≤ 0 ∨ l.rect.h ≤ 0) then true
    else s.routes.all fun (r : Route) => !DirectStraighten.polylineHitsRectOpen r.points l.rect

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
        let maxBoxCross := s.boxes.foldl (fun (acc : Int) (b : Box) =>
          let span := DirectStraighten.boxCrossSpan b.rect rankIsX
          max acc span.2) (0 : Int)
        let rawLanes := collectReturnLanes s rankIsX maxBoxCross
        match rawLanes with
        | [] => s
        | l0 :: rest =>
          let baseLane := rest.foldl (fun (acc : Int) (l : ReturnLane) => min acc l.oldLane) l0.oldLane
          let sortedLanes := rawLanes.mergeSort fun a b =>
            decide (a.spanLen < b.spanLen ∨
              (a.spanLen = b.spanLen ∧
                (b.sourceCross < a.sourceCross ∨
                  (b.sourceCross = a.sourceCross ∧ a.routeIdx ≤ b.routeIdx))))
          match applyReturnLanesWalk s baseLane (0 : Int) rankIsX sortedLanes with
          | none => s
          | some trial0 =>
            let maxX1 := trial0.labels.foldl
              (fun (acc : Int) (l : SceneLabel) => max acc (l.rect.x + l.rect.w + stateSlot))
              trial0.canvas.w
            let maxY1 := trial0.labels.foldl
              (fun (acc : Int) (l : SceneLabel) => max acc (l.rect.y + l.rect.h + stateSlot))
              trial0.canvas.h
            let maxX := trial0.routes.foldl (fun (acc : Int) (r : Route) =>
              r.points.foldl (fun (mx : Int) (p : Point) => max mx (p.x + stateSlot)) acc) maxX1
            let maxY := trial0.routes.foldl (fun (acc : Int) (r : Route) =>
              r.points.foldl (fun (my : Int) (p : Point) => max my (p.y + stateSlot)) acc) maxY1
            if !DirectStraighten.withinLimitB maxX || !DirectStraighten.withinLimitB maxY then s
            else
              let trial : Scene := { trial0 with canvas := ⟨maxX, maxY⟩ }
              if Validator.check trial.layoutDump &&
                  (wellFormedReason trial.layoutDump).isNone &&
                  Flowchart.feedbackImproves s trial beforeCross &&
                  routesClearOfCaptions trial then
                trial
              else s

end State
end Kinds
end Elegant
