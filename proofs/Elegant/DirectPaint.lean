import Elegant.Kinds.Common

set_option autoImplicit false

namespace Elegant.Direct

private def redraw (context : Profile × Route) (points : Point × Point) (start : String) (items : List Primitive) :
    List Primitive :=
  let (a, b) := points
  let (profile, old) := context
  let fixed := profile == .vector && old.points.head? == some a && old.points.getLast? == some b
  let rec go (pending : String) : List Primitive → List Primitive
    | [] => []
    | .polyline ps corner style :: rest =>
      let line := if style.style != "edge" then ps else if fixed then [ps.headD a, ps.getLast?.getD b] else [a, b]
      .polyline line corner style :: go pending rest
    | .markerRef name atPt oldAxis :: rest =>
      let (tip, neighbor) := if pending == name then (a, b) else (b, a)
      let mark := if fixed && atPt != a && atPt != b then Primitive.markerRef name atPt oldAxis else Primitive.markerRef name tip (Layered.PipelineImpl.markerAxis neighbor tip)
      mark :: go "" rest
    | item :: rest => item :: go pending rest
  go start items

private def paintEdge (s : Scene) (markers : List RouteMarkers) (change : Route × Route) (g : Group) : Group :=
  let (old, r) := change
  match r.points with
  | [a, b] =>
    let ends := markers.find? (·.owner == g.owner)
    let start := (ends.map (·.startMarker)).getD ""
    let raw := { g with items := redraw (s.profile, old) (a, b) start g.items }
    let edge := { s with routes := [r], items := [raw] }
    ((edge.projectCellAttachments ends.toList).items.head?).getD raw
  | _ => g

def paint (m : Model) (s : Scene) (routes : List Route) : List Group :=
  let changes := (s.routes.zip routes).filterMap fun (before, after) =>
    if before.points == after.points then none else some (before, after)
  if changes.isEmpty then s.items else
  let markers := Kinds.Common.routeMarkers m
  s.items.map fun g =>
    if g.role != .edge then g else
    match changes.find? (·.1.id == g.owner) with
    | some r => paintEdge s markers r g
    | none => g

end Elegant.Direct
