import Elegant.Layered.LaneBands

set_option autoImplicit false

namespace Elegant.Layered.LaneBands

private def centeredText : SceneText :=
  { rect := ⟨10, 5, 20, 1⟩
    role := .label
    size := 14
    align := .middle
    style := "text"
    lines := [[⟨"A", false, false⟩]] }

private def textScene : Scene :=
  { kind := "swimlane", profile := .cell, options := { profile := .cell }
    canvas := ⟨50, 15⟩
    items := [⟨.node, "A", [.text centeredText]⟩] }

-- Centering reserves the actual glyph span, leaving the ordinary side port clear.
#guard (textObstacles .x textScene).map
  (fun o => (o.cross0, o.cross1, o.rank0, o.rank1)) == [(18, 21, 4, 7)]
#guard (textObstacles .x textScene).all fun o => !o.hits ⟨30, 5⟩ ⟨31, 5⟩

private def stubEnds : RouteEnds :=
  ⟨⟨29, 5⟩, ⟨40, 5⟩, ⟨5, 31⟩, ⟨5, 38⟩, 2, 2⟩

-- The searched middle lies between the reservations. Either fixed stub can
-- still intersect a glyph, and therefore must invalidate the complete route.
#guard match findRoute .y stubEnds [textObstacle .y ⟨29, 5, 1, 1⟩] 5 (routeAttempts 2 []) with
  | .error .domain => true
  | _ => false
#guard match findRoute .y stubEnds [textObstacle .y ⟨39, 5, 1, 1⟩] 5 (routeAttempts 2 []) with
  | .error .domain => true
  | _ => false

-- Node text does not create an additional vector obstacle.
#guard (textObstacles .y { textScene with options := { profile := .vector } }).isEmpty
#guard match findRoute .y stubEnds [] 5 (routeAttempts 2 []) with
  | .ok pts => decide (pts = [⟨29, 5⟩, ⟨40, 5⟩])
  | .error _ => false

-- A reserved search rejects the only line running along another route; the attempts
-- then fall back to the obstacle-only search.
private def stubReserved : List Reservation := [⟨⟨5, 33⟩, ⟨5, 36⟩, .cell, true⟩]
#guard match findRoute .y stubEnds [] 5 [(2, stubReserved), (0, stubReserved)] with
  | .error .domain => true
  | _ => false
#guard match findRoute .y stubEnds [] 5 (routeAttempts 2 stubReserved) with
  | .ok pts => decide (pts = [⟨29, 5⟩, ⟨40, 5⟩])
  | .error _ => false

-- Line placement uses floor division for negative odd gaps and does not clip
-- supplied lines to the declared height. A space still occupies a cell.
#guard decide ((Text.Place.positionedLines
  { centeredText with rect := ⟨10, 5, 0, 0⟩, lines := [[⟨"ABC", false, false⟩], [⟨" ", false, false⟩]] }).map (·.rect) =
  [⟨8, 5, 3, 1⟩, ⟨9, 6, 1, 1⟩])

-- Joined runs are sanitized before measuring, so a terminal control reserves
-- the replacement glyph that placement will attempt.
#guard decide ((Text.Place.positionedLines
  { centeredText with align := .start, lines := [[⟨"A", false, false⟩, ⟨String.singleton (Char.ofNat 0x85), false, false⟩]] }).map
  (·.rect) = [⟨10, 5, 2, 1⟩])

private def inRangeDetour (sign : Int) : Bool :=
  let y := sign * (COORD_LIMIT - 896)
  let entry := sign * (COORD_LIMIT - 128)
  let ends : RouteEnds := ⟨⟨1024, y⟩, ⟨9216, y⟩, ⟨1024, entry⟩, ⟨9216, entry⟩,
    if sign > 0 then 2 else 3, if sign > 0 then 3 else 2⟩
  let near := if sign > 0 then COORD_LIMIT - 1600 else -COORD_LIMIT + 320
  let text := textObstacle .x ⟨4024, near, 2000, 1280⟩ (4 * 64)
  match findRoute .x ends [text, ⟨128, 256, 128, 256⟩] 3072 (routeAttempts 768 []) with
  | .error _ => false
  | .ok points => points.all (fun p => decide (WithinLimit p.x ∧ WithinLimit p.y)) &&
      (points.zip points.tail).all (fun q => !text.hits (Axis.x.grid q.1) (Axis.x.grid q.2))

#guard inRangeDetour 1
#guard inRangeDetour (-1)

end Elegant.Layered.LaneBands
