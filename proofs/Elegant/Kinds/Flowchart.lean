import Elegant.Model
import Elegant.Layered.Pipeline
import Elegant.Layered.LayeredAdmission
import Elegant.Kinds.FlowchartIcons
import Elegant.Kinds.FlowchartFeedback
import Elegant.Layered.RouteOrientation

set_option autoImplicit false
/-! Flowchart model adapter. Box-owned labels provide node text; route-owned label records
reach the family in model order. The family measures them and raises labelled-edge minimum
lengths to two before ranking. Markers and strokes remain scene metadata. Icon nodes (shapes
`icon`, `iconCircle`, `iconRounded`, `iconSquare`) get the built-in `unknown` icon after the
family scene is assembled (`FlowchartIcons`).

The layout runs the family call under the shared `Layered.admit` guard: an input with an
empty box id, a box id equal to a route id, a non-exclusive fixed-size box, or a fixed size
with zero or negative width or height answers `.error (.geometry .domain)`. -/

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

def input (m : Model) : Layered.Input :=
  { kind := m.kind
    boxes := m.boxes
    routes := m.routes
    texts := m.boxes.map (boxText m)
    edges := m.routes.map edgeOptions
    labels := m.labels }

def family (m : Model) : Except LayoutFailure Layered.FamilyResult := do
  let result ← Layered.admit (input m) (Layered.layoutFamily (input m) m.options)
  let markers : List RouteMarkers := m.routes.map fun r =>
    ⟨r.id, sceneMarker r.markerStart, sceneMarker r.markerEnd⟩
  pure { result with scene := placeIcons m (result.scene.projectCellAttachments markers) }

def restore (ids : Std.HashSet String) (s : Scene) : Scene :=
  { s with
    routes := s.routes.map (Layered.orientFeedbackRoute ids.contains)
    items := restoreItems ids s.items }

def choose (m : Model) (base : Layered.FamilyResult) : Layered.FamilyResult :=
  if m.options.profile == .cell || m.options.thoroughness == 1 then base
  else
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

def layout (m : Model) : Except LayoutFailure Layered.FamilyResult :=
  (family m).map (choose m)

end Flowchart
end Kinds
end Elegant
