import Elegant.DirectStraighten

set_option autoImplicit false

namespace Elegant
namespace Kinds
namespace Flowchart

private def hubSlot : Int := 768
private def hubGap : Int := 256

private def routeDegree (routes : List Route) (id : String) : Nat :=
  routes.foldl (fun acc r =>
    if r.fromId == r.toId then acc
    else
      let d1 := if r.fromId == id then 1 else 0
      let d2 := if r.toId == id then 1 else 0
      acc + d1 + d2) 0

private def isLabelledRoute (labels : List SceneLabel) (routeId : String) : Bool :=
  labels.any fun l => l.owner == routeId

private def hasUnlabelledEdge (routes : List Route) (labels : List SceneLabel)
    (u v : String) : Bool :=
  routes.any fun r =>
    r.fromId != r.toId && r.fromId == u && r.toId == v && !isLabelledRoute labels r.id

private def nodeHasReciprocal (routes : List Route) (labels : List SceneLabel)
    (id : String) : Bool :=
  routes.any fun r =>
    r.fromId != r.toId && !isLabelledRoute labels r.id &&
      ((r.fromId == id && hasUnlabelledEdge routes labels r.toId id) ||
        (r.toId == id && hasUnlabelledEdge routes labels id r.fromId))

private def reciprocalHubs (m : Model) (s : Scene) : List String :=
  let raw := (m.boxes.filter fun b =>
    b.role == .node && b.exclusive &&
      decide (4 ≤ routeDegree s.routes b.id) &&
      nodeHasReciprocal s.routes s.labels b.id).map (·.id)
  raw.mergeSort fun a b => decide (routeDegree s.routes b ≤ routeDegree s.routes a)

private def corridorUnblocked (boxes : List Box) (hubId peerId : String)
    (hRank uRank : Int) (uRect : Rect) (rankIsX : Bool) : Bool :=
  let rLo := min hRank uRank
  let rHi := max hRank uRank
  let (uCrossLo, uCrossHi) := DirectStraighten.boxCrossSpan uRect rankIsX
  boxes.all fun b =>
    if !b.exclusive || b.id == hubId || b.id == peerId then true
    else
      let (bRLo, bRHi) := DirectStraighten.boxRankSpan b.rect rankIsX
      if decide (bRHi ≤ rLo ∨ rHi ≤ bRLo) then true
      else
        let (bCLo, bCHi) := DirectStraighten.boxCrossSpan b.rect rankIsX
        !decide (bCLo - hubGap < uCrossHi ∧ uCrossLo < bCHi + hubGap)

private def hubRouteClear (s : Scene) (r : Route) (pts : List Point) : Bool :=
  if !DirectStraighten.isOrthoPolyline pts || !DirectStraighten.pointsBounded pts then false
  else
    let d := s.layoutDump
    match pts.head?, pts.getLast?,
        s.boxes.find? (fun b => b.id == r.fromId),
        s.boxes.find? (fun b => b.id == r.toId) with
    | some first, some last, some fb, some tb =>
      DirectStraighten.onBoxBoundaryB first fb.rect &&
        DirectStraighten.onBoxBoundaryB last tb.rect &&
        !(fb.exclusive && DirectStraighten.polylineHitsRectOpen pts fb.rect) &&
        !(tb.exclusive && DirectStraighten.polylineHitsRectOpen pts tb.rect) &&
        (s.boxes.all fun b =>
          if !b.exclusive || b.id == r.fromId || b.id == r.toId ||
              DirectStraighten.inRouteScopeB d r.fromId r.toId b.id then true
          else !DirectStraighten.polylineHitsRectOpen pts b.rect) &&
        (s.labels.all fun l =>
          if decide (l.rect.w ≤ 0 ∨ l.rect.h ≤ 0) then true
          else
            match DirectStraighten.inflateRect64 l.rect hubGap with
            | none => false
            | some padded => !DirectStraighten.polylineHitsRectOpen pts padded)
    | _, _, _, _ => false

private structure HubEdge where
  routeIdx : Nat
  peerId : String
  peerRect : Rect
  peerRank : Int
  peerCenter2 : Int

private def hasPinnedSides (m : Model) (idx : Nat) : Bool :=
  match m.routes[idx]? with
  | some mr => mr.fromSide != .none || mr.toSide != .none
  | none => false

private def collectEligibleHubEdges (m : Model) (trial : Scene) (claimed : List Nat)
    (hubId : String) (hRect : Rect) (dir : Int) (rankIsX : Bool) : List HubEdge :=
  let hRank := DirectStraighten.boxRankFace hRect rankIsX dir
  trial.routes.zipIdx.filterMap fun pair =>
    let r := pair.1
    let idx := pair.2
    if claimed.contains idx || !r.orthogonal || r.fromId == r.toId ||
        isLabelledRoute trial.labels r.id || hasPinnedSides m idx then
      none
    else
      let peerOpt :=
        if r.fromId == hubId then some r.toId
        else if r.toId == hubId then some r.fromId
        else none
      match peerOpt with
      | none => none
      | some peerId =>
        match trial.boxes.find? (fun b => b.id == peerId && b.role == "node" && b.exclusive) with
        | none => none
        | some peerBox =>
          let uRect := peerBox.rect
          let uRank := DirectStraighten.boxRankFace uRect rankIsX (-dir)
          if decide (dir * (uRank - hRank) < 2 * hubSlot) then none
          else if !corridorUnblocked trial.boxes hubId peerId hRank uRank uRect rankIsX then none
          else
            let (uLo, uHi) := DirectStraighten.boxCrossSpan uRect rankIsX
            some ⟨idx, peerId, uRect, uRank, uLo + uHi⟩

private def peerCrossForPos (eligible : List HubEdge) (rankIsX : Bool) (pos : Nat) : Int :=
  match eligible[pos]? with
  | none => 0
  | some e =>
    let samePeer := (eligible.zipIdx.filter fun p => p.1.peerId == e.peerId).mergeSort
      fun a b => decide (a.1.routeIdx ≤ b.1.routeIdx)
    let ku : Int := samePeer.length
    let (uLo, uHi) := DirectStraighten.boxCrossSpan e.peerRect rankIsX
    let uLen := uHi - uLo
    match samePeer.findIdx? (fun p => p.2 == pos) with
    | none => uLo + Int.tdiv uLen 2
    | some j => uLo + Int.tdiv (((j + 1 : Nat) : Int) * uLen) (ku + 1)

private def assignChannelStep (uppers lowers : List Nat) (pos : Nat) : Int :=
  match uppers.findIdx? (· == pos) with
  | some i => (i : Int)
  | none =>
    match lowers.reverse.findIdx? (· == pos) with
    | some j => ((uppers.length + j : Nat) : Int)
    | none => 0

private def routeHubSide (m : Model) (hubId : String) (hRect : Rect) (dir : Int)
    (rankIsX : Bool) (state : Scene × List Nat × Bool) : Scene × List Nat × Bool :=
  let (trial0, claimed0, changed0) := state
  let rawEligible := collectEligibleHubEdges m trial0 claimed0 hubId hRect dir rankIsX
  if decide (rawEligible.length < 2) then state
  else
    let eligible := rawEligible.mergeSort fun a b =>
      decide (a.peerCenter2 < b.peerCenter2 ∨
        (a.peerCenter2 = b.peerCenter2 ∧ a.routeIdx ≤ b.routeIdx))
    let (hCrossLo, hCrossHi) := DirectStraighten.boxCrossSpan hRect rankIsX
    let hCrossLen := hCrossHi - hCrossLo
    let k : Int := eligible.length
    let pCross : List Int := (List.range eligible.length).map fun pos =>
      hCrossLo + Int.tdiv (((pos + 1 : Nat) : Int) * hCrossLen) (k + 1)
    let qCross : List Int := (List.range eligible.length).map (peerCrossForPos eligible rankIsX)
    let hRank := DirectStraighten.boxRankFace hRect rankIsX dir
    let firstPeerRank := match eligible.head? with | some e => e.peerRank | none => hRank
    let nearRank := eligible.foldl (fun acc e =>
      if decide (0 < dir) then min acc e.peerRank else max acc e.peerRank) firstPeerRank
    let span := max 0 (((nearRank - hRank).natAbs : Int) - 2 * hubSlot)
    let uppers := (List.range eligible.length).filter fun pos =>
      decide ((qCross[pos]?).getD 0 < (pCross[pos]?).getD 0)
    let lowers := (List.range eligible.length).filter fun pos =>
      decide ((pCross[pos]?).getD 0 < (qCross[pos]?).getD 0)
    let mCount : Int := (uppers.length + lowers.length : Nat)
    eligible.zipIdx.foldl (fun acc pair =>
      let e := pair.1
      let pos := pair.2
      let (curTrial, curClaimed, curChanged) := acc
      let pc := (pCross[pos]?).getD hCrossLo
      let qc := (qCross[pos]?).getD pc
      let step := assignChannelStep uppers lowers pos
      match DirectStraighten.makeRankCrossPoint hRank pc rankIsX,
          DirectStraighten.makeRankCrossPoint e.peerRank qc rankIsX,
          curTrial.routes[e.routeIdx]? with
      | some p0, some p3, some rOrig =>
        let rawOpt : Option (List Point) :=
          if pc == qc then some [p0, p3]
          else
            let dist := Int.tdiv ((step + 1) * span) (mCount + 1)
            let ch := hRank + dir * (hubSlot + dist)
            match DirectStraighten.makeRankCrossPoint ch pc rankIsX,
                DirectStraighten.makeRankCrossPoint ch qc rankIsX with
            | some p1, some p2 => some [p0, p1, p2, p3]
            | _, _ => none
        match rawOpt with
        | none => acc
        | some rawPts =>
          let oriented := if rOrig.fromId != hubId then rawPts.reverse else rawPts
          let cand := DirectStraighten.simplifyOrtho oriented
          if hubRouteClear curTrial rOrig cand then
            let nextRoutes := DirectStraighten.setListAt curTrial.routes e.routeIdx
              { rOrig with points := cand }
            let nextItems := DirectStraighten.retargetEdgeGroups curTrial.items rOrig.id
              rOrig.points cand
            ({ curTrial with routes := nextRoutes, items := nextItems },
              e.routeIdx :: curClaimed, true)
          else acc
      | _, _, _ => acc) (trial0, claimed0, changed0)

def trialReciprocalHubPorts (m : Model) (base : Scene) : Option Scene :=
  let hubs := reciprocalHubs m base
  if hubs.isEmpty then none
  else
    let rankIsX := DirectStraighten.isRankX base.options.direction
    let (finalTrial, _, changedAny) := hubs.foldl (fun st hubId =>
      match st.1.boxes.find? (fun b => b.id == hubId) with
      | none => st
      | some hb =>
        let st1 := routeHubSide m hubId hb.rect 1 rankIsX st
        routeHubSide m hubId hb.rect (-1) rankIsX st1) (base, [], false)
    if changedAny then some finalTrial else none

end Flowchart
end Kinds
end Elegant
