import Elegant.Model
import Elegant.Kinds.Common
import Elegant.Kinds.OutlinePorts
import Elegant.Layered.Pipeline
import Elegant.Layered.LayeredAdmission
import Elegant.Kinds.FlowchartIcons
import Elegant.Kinds.FlowchartFeedback
import Elegant.Kinds.FlowchartHub
import Elegant.Layered.RouteOrientation
import ElegantGeometry.Trig

set_option autoImplicit false
/-! Flowchart model adapter. Box-owned labels provide node text; route-owned label records
reach the family in model order. Non-rectangular flowchart shapes reserve interior clearance via
`fixedSizes`, paint their selected node outlines after layout, and project vector route endpoints
and arrowheads onto the painted outlines before icon placement. -/

namespace Elegant
namespace Kinds
namespace Flowchart

def boxText (m : Model) (b : ModelBox) : String :=
  modelBoxText m b

def routeMinLength : Int := 1

def sceneMarker (name : String) : String :=
  if name == "none" then "" else name

def edgeOptions (r : ModelRoute) : Layered.EdgeOptions :=
  ⟨sceneMarker r.markerStart, sceneMarker r.markerEnd, r.stroke, routeMinLength⟩

def shapeKind (shape : String) : String :=
  match (shape.splitOn ":").headD "" with
  | "" | "rect" | "squareRect" | "icon" | "iconSquare" | "imageSquare" | "labelRect" | "text" => ""
  | "rounded" | "roundedRect" | "iconRounded" | "state" | "bpmn-activity" | "delay"
  | "bow-rect" | "curv-trap" | "console" | "browser" => "rounded"
  | "stadium" => "stadium"
  | "subroutine" | "fr-rect" => "subroutine"
  | "cylinder" | "cyl" | "h-cyl" | "bpmn-data-store" => "cylinder"
  | "lin-cyl" => "lin-cyl"
  | "diamond" | "diam" | "bpmn-gateway" => "diamond"
  | "circle" | "sm-circ" | "f-circ" | "cross-circ" | "iconCircle" | "bpmn-start" | "bpmn-end" =>
    "circle"
  | "doublecircle" | "dbl-circ" | "fr-circ" | "bpmn-intermediate" | "bpmn-boundary" =>
    "doublecircle"
  | "ellipse" => "ellipse"
  | "hexagon" | "hex" => "hexagon"
  | "lean_right" | "lean-r" => "lean-r"
  | "lean_left" | "lean-l" => "lean-l"
  | "trapezoid" | "trap-b" => "trap-b"
  | "inv_trapezoid" | "trap-t" => "trap-t"
  | "odd" => "odd"
  | "doc" => "doc"
  | "lin-doc" => "lin-doc"
  | _ => ""

def needsSize (profile : Profile) (kind : String) : Bool :=
  match kind with
  | "" | "rounded" => false
  | "cylinder" | "lin-cyl" | "doublecircle" => profile == .vector
  | _ => true

def sizeForKind (profile : Profile) (kind : String) (tw th : Int) : Except LayoutError Size :=
  let padX := LayoutConst.node_pad_x.get profile
  let padY := LayoutConst.node_pad_y.get profile
  let border := LayoutConst.node_border.get profile
  let minW := LayoutConst.node_min_w.get profile
  let minH := LayoutConst.node_min_h.get profile
  let baseW := max (tw + 2 * padX + 2 * border) minW
  let baseH := max (th + 2 * padY + 2 * border) minH
  let (w, h) : Int × Int :=
    match kind with
    | "stadium" =>
      let side := max padX (Int.tdiv baseH 2)
      (max (tw + 2 * side + 2 * border) minW, baseH)
    | "subroutine" => (max (tw + 4 * padX + 2 * border) minW, baseH)
    | "cylinder" | "lin-cyl" => (baseW, max (th + 2 * padY + 2 * border + 768) minH)
    | "diamond" =>
      (max (2 * tw + 2 * padX + 2 * border) minW, max (2 * th + 2 * padY + 2 * border) minH)
    | "circle" | "doublecircle" =>
      if profile == .cell then (max (baseW + 2) 5, max (baseH + 2) 4)
      else
        let iw := tw + 2 * padX
        let ih := th + 2 * padY
        let root : Int := Nat.sqrt (iw * iw + ih * ih).toNat
        let ring : Int := if kind == "doublecircle" then 514 else 2
        let raw := root + ring
        let d := max (raw + raw % 2) (max minW minH)
        (d, d)
    | "ellipse" =>
      if profile == .cell then (max (baseW + 2) 5, max (baseH + 2) 4)
      else
        let iw := tw + 2 * padX
        let ih := th + 2 * padY
        let rw := Int.fdiv (iw * 91) 64 + 2 * border
        let rh := Int.fdiv (ih * 91) 64 + 2 * border
        (max (rw + rw % 2) minW, max (rh + rh % 2) minH)
    | "hexagon" | "lean-r" | "lean-l" | "trap-b" | "trap-t" | "odd" =>
      let inset := Int.tdiv baseH 2
      (max (tw + 2 * padX + 2 * inset + 2 * border) minW, baseH)
    | "doc" | "lin-doc" =>
      let extraX := if kind == "lin-doc" then padX else 0
      (max (tw + 2 * padX + extraX + 2 * border) minW, baseH + Int.tdiv baseH 7)
    | _ => (baseW, baseH)
  Common.checkSize w h

def sizes (m : Model) : Except LayoutError (List (String × Size)) := do
  let profile := m.options.profile
  let metric ← Common.labelMetric profile m.options.fontFamily
  let maxWidth := if profile == .cell then m.options.maxWidth else 0
  let target := Measure.wrapTarget metric.profile 0 maxWidth
  let lineH := LayoutConst.line_h.get profile
  m.boxes.filterMapM fun b => do
    if b.role == .node && b.exclusive then
      let kind := shapeKind b.shape
      if needsSize profile kind then
        let lines ← StyledMeasure.wrap metric target (boxText m b).toList
        let tw := Common.widest lines
        let th ← Measure.checkedI32 ((lines.length : Int) * lineH)
        let sz ← sizeForKind profile kind tw th
        pure (some (b.id, Common.withFamilyMinimum profile sz))
      else pure none
    else pure none

def input (m : Model) (fixed : List (String × Size) := []) : Layered.Input :=
  { kind := m.kind
    boxes := m.boxes
    routes := m.routes
    texts := m.boxes.map (boxText m)
    edges := m.routes.map edgeOptions
    labels := m.labels
    fixedSizes := fixed }

private def nodePaint : Paint := { style := "node" }
private def rulePaint : Paint := { style := "rule" }

private def polygonOf (points : List (Int × Int)) : List Primitive :=
  [.polygon (points.map fun p => ⟨p.1, p.2⟩) nodePaint]

private def subroutineOutline (profile : Profile) (r : Rect) : List Primitive :=
  let right := r.x + r.w
  let bottom := r.y + r.h
  match profile with
  | .cell =>
    let inset := min 1 (Int.tdiv r.w 3)
    let bot := max r.y (bottom - 1)
    let leftX := r.x + inset
    let rightX := max leftX (right - 1 - inset)
    [.rect r nodePaint,
     .polyline [⟨leftX, r.y⟩, ⟨leftX, bot⟩] 0 rulePaint,
     .polyline [⟨rightX, r.y⟩, ⟨rightX, bot⟩] 0 rulePaint]
  | .vector =>
    let inset := min (LayoutConst.node_pad_x.get profile) (Int.tdiv r.w 3)
    [.rect r nodePaint,
     .polyline [⟨r.x + inset, r.y⟩, ⟨r.x + inset, bottom⟩] 0 rulePaint,
     .polyline [⟨right - inset, r.y⟩, ⟨right - inset, bottom⟩] 0 rulePaint]

private def cylinderOutline (profile : Profile) (r : Rect) (lined : Bool) : List Primitive :=
  match profile with
  | .cell => [.roundRect r 0 nodePaint]
  | .vector =>
    let right := r.x + r.w
    let bottom := r.y + r.h
    let rx := Int.tdiv r.w 2
    let cx := r.x + rx
    let ry := min 384 (Int.tdiv r.h 4)
    let topY := r.y + ry
    let botY := bottom - ry
    let dx := Int.fdiv (rx * 18097) 32768
    let dy := Int.fdiv (ry * 18097) 32768
    let rim (y : Int) : Primitive :=
      .path [.M ⟨r.x, y⟩,
             .C ⟨r.x, y + dy⟩ ⟨cx - dx, y + ry⟩ ⟨cx, y + ry⟩,
             .C ⟨cx + dx, y + ry⟩ ⟨right, y + dy⟩ ⟨right, y⟩] rulePaint
    let body : Primitive :=
      .path [.M ⟨r.x, topY⟩,
             .C ⟨r.x, topY - dy⟩ ⟨cx - dx, r.y⟩ ⟨cx, r.y⟩,
             .C ⟨cx + dx, r.y⟩ ⟨right, topY - dy⟩ ⟨right, topY⟩,
             .L ⟨right, botY⟩,
             .C ⟨right, botY + dy⟩ ⟨cx + dx, bottom⟩ ⟨cx, bottom⟩,
             .C ⟨cx - dx, bottom⟩ ⟨r.x, botY + dy⟩ ⟨r.x, botY⟩,
             .Z] nodePaint
    [body, rim topY] ++ (if lined then [rim (topY + Int.tdiv ry 2)] else [])

private def documentOutline (r : Rect) (lined : Bool) : Except LayoutError (List Primitive) := do
  let amplitude := Int.tdiv r.h 8
  let baseline := r.y + r.h - amplitude
  let wave ← (List.range 33).mapM fun (i : Nat) => do
    let index : Int := i
    let x ← Measure.checkedI32 (r.x + Int.fdiv (r.w * index) 32)
    let y ← Measure.checkedI32 (baseline + Int.fdiv (amplitude * sinQ15 (index * 2048)) 32768)
    pure (Point.mk x y)
  let poly := Primitive.polygon ([⟨r.x, r.y⟩, ⟨r.x, baseline⟩] ++ wave ++ [⟨r.x + r.w, r.y⟩]) nodePaint
  if lined then
    let lineX := r.x + Int.tdiv r.w 22
    pure [poly, .polyline [⟨lineX, r.y⟩, ⟨lineX, baseline⟩] 0 rulePaint]
  else pure [poly]

def outline (profile : Profile) (kind : String) (r : Rect) :
    Except LayoutError (List Primitive) := do
  let _ ← Measure.checkedI32 (r.x + r.w)
  let _ ← Measure.checkedI32 (r.y + r.h)
  let right := r.x + r.w
  let bottom := r.y + r.h
  let cx := r.x + Int.tdiv r.w 2
  let cy := r.y + Int.tdiv r.h 2
  let inset := min (Int.tdiv r.h 2) (Int.tdiv r.w 4)
  match kind with
  | "rounded" => pure [.roundRect r (LayoutConst.corner_radius.get profile) nodePaint]
  | "stadium" =>
    let rad := match profile with | .vector => Int.tdiv (min r.w r.h) 2 | .cell => 0
    pure [.roundRect r rad nodePaint]
  | "subroutine" => pure (subroutineOutline profile r)
  | "cylinder" => pure (cylinderOutline profile r false)
  | "lin-cyl" => pure (cylinderOutline profile r true)
  | "diamond" => pure (polygonOf [(cx, r.y), (right, cy), (cx, bottom), (r.x, cy)])
  | "circle" | "ellipse" => pure [.ellipse cx cy (Int.tdiv r.w 2) (Int.tdiv r.h 2) nodePaint]
  | "doublecircle" =>
    match profile with
    | .cell => pure [.rect r { style := "node", line := .double }]
    | .vector =>
      let rx := Int.tdiv r.w 2
      let ry := Int.tdiv r.h 2
      pure [.ellipse cx cy rx ry nodePaint,
            .ellipse cx cy (max 1 (rx - 256)) (max 1 (ry - 256)) rulePaint]
  | "hexagon" =>
    pure (polygonOf [(r.x + inset, r.y), (right - inset, r.y), (right, cy),
      (right - inset, bottom), (r.x + inset, bottom), (r.x, cy)])
  | "lean-r" =>
    pure (polygonOf [(r.x + inset, r.y), (right, r.y), (right - inset, bottom), (r.x, bottom)])
  | "lean-l" =>
    pure (polygonOf [(r.x, r.y), (right - inset, r.y), (right, bottom), (r.x + inset, bottom)])
  | "trap-b" =>
    pure (polygonOf [(r.x + inset, r.y), (right - inset, r.y), (right, bottom), (r.x, bottom)])
  | "trap-t" =>
    pure (polygonOf [(r.x, r.y), (right, r.y), (right - inset, bottom), (r.x + inset, bottom)])
  | "odd" =>
    pure (polygonOf [(r.x, r.y), (right, r.y), (right, bottom), (r.x, bottom), (r.x + inset, cy)])
  | "doc" => documentOutline r false
  | "lin-doc" => documentOutline r true
  | _ => pure [.rect r nodePaint]

private def keepText : Primitive → Option Primitive
  | .text t => some (.text t)
  | _ => none

def shapeScene (m : Model) (s : Scene) : Except LayoutError Scene := do
  let items ← s.items.mapM fun g =>
    if g.role != .node then pure g
    else
      match m.boxes.find? (fun b => b.id == g.owner && b.role == .node),
          s.boxes.find? (fun b => b.id == g.owner) with
      | some b, some placed => do
        let kind := shapeKind b.shape
        if kind.isEmpty then pure g
        else
          let shapes ← outline m.options.profile kind placed.rect
          pure { g with items := shapes ++ g.items.filterMap keepText }
      | _, _ => pure g
  pure { s with items := items }

theorem outlineProject_layoutDump (m : Model) (s : Scene) :
    ({ s with items := OutlinePorts.project m s s.items }).layoutDump = s.layoutDump :=
  rfl

theorem shapeScene_layoutDump {m : Model} {s s' : Scene} (h : shapeScene m s = .ok s') :
    s'.layoutDump = s.layoutDump := by
  unfold shapeScene at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    subst h
    rfl

def decorate (m : Model) (s : Scene) : Except LayoutError Scene :=
  match shapeScene m s with
  | .error e => .error e
  | .ok shaped =>
    let projected : Scene := { shaped with items := OutlinePorts.project m shaped shaped.items }
    let markers : List RouteMarkers := m.routes.map fun r =>
      ⟨r.id, sceneMarker r.markerStart, sceneMarker r.markerEnd⟩
    .ok (placeIcons m (projected.projectCellAttachments markers))

theorem decorate_layoutDump {m : Model} {s s' : Scene} (h : decorate m s = .ok s') :
    s'.layoutDump = s.layoutDump := by
  unfold decorate at h
  cases hs : shapeScene m s with
  | error e => simp [hs] at h
  | ok shaped =>
    simp only [hs, Except.ok.injEq] at h
    subst h
    exact (placeIcons_layoutDump _ _).trans
      ((Scene.projectCellAttachments_layoutDump _ _).trans
      ((outlineProject_layoutDump m shaped).trans (shapeScene_layoutDump hs)))

def family (m : Model) : Except LayoutFailure Layered.FamilyResult :=
  match sizes m with
  | .error e => .error (.geometry e)
  | .ok fixed =>
    match Layered.admit (input m fixed) (Layered.layoutFamily (input m fixed) m.options) with
    | .error e => .error e
    | .ok result =>
      match decorate m result.scene with
      | .error e => .error (.geometry e)
      | .ok scene => .ok { result with scene := scene }

def restore (ids : Std.HashSet String) (s : Scene) : Scene :=
  { s with
    routes := s.routes.map (Layered.orientFeedbackRoute ids.contains)
    items := restoreItems ids s.items }

def chooseFeedback (m : Model) (base : Layered.FamilyResult) : Layered.FamilyResult :=
  let ids := feedbackIds m
  if ids.isEmpty then base
  else
    let crossings := crossingCount base.scene
    if crossings = 0 then base
    else
      match family (reverseModel ids m) with
      | .error _ => base
      | .ok alternative =>
        let trial := restore ids alternative.scene
        let best := if feedbackImproves base.scene trial crossings then
          { alternative with scene := trial } else base
        { best with budgetExhausted := base.budgetExhausted || alternative.budgetExhausted }

def chooseHub (m : Model) (best : Layered.FamilyResult) : Layered.FamilyResult :=
  let crossings := crossingCount best.scene
  if crossings = 0 then best
  else
    match trialReciprocalHubPorts m best.scene with
    | none => best
    | some rawTrial =>
      let hubTrial : Scene :=
        { rawTrial with items := OutlinePorts.project m rawTrial rawTrial.items }
      if Validator.check hubTrial.layoutDump = true ∧
          feedbackImproves best.scene hubTrial crossings = true then
        { best with scene := hubTrial }
      else best

def choose (m : Model) (base : Layered.FamilyResult) : Layered.FamilyResult :=
  if m.options.profile == .cell || decide (m.options.thoroughness ≤ 1) then base
  else chooseHub m (chooseFeedback m base)

def layout (m : Model) : Except LayoutFailure Layered.FamilyResult :=
  (family m).map (choose m)

end Flowchart
end Kinds
end Elegant
