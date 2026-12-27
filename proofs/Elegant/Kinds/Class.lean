import Elegant.Kinds.Common
import Elegant.Layered.LayeredAdmission

set_option autoImplicit false

/-! Class model adapter. A class box carries its three compartments (heading, attributes,
methods) in its box label, joined by blank lines. If a member contains a blank row, the model
supplies the physical row counts. Otherwise the last two blank lines delimit the compartments.
The adapter measures each compartment as styled text (the heading as a
label, the members as body text), sizes the box as a compartment table (class-051, class-052),
runs the layered family with those sizes (excluding `<route>.start` and `<route>.end` endpoint
multiplicities from the center-label stack while reserving minimum edge length two when present),
replaces each class group's drawing by the table drawing, and places endpoint multiplicities
beside their authored source and target endpoints. -/

namespace Elegant
namespace Kinds
namespace Class

/-- The three compartments of a class: heading lines, attribute rows, method rows. -/
structure Table where
  head : List String
  attributes : List String
  methods : List String
deriving DecidableEq, Repr

def Table.compartments (t : Table) : List (List String) := [t.head, t.attributes, t.methods]

/-! ### Label text -/

/-- Split at line breaks; the empty text is one empty line. -/
def splitLines : List Char → List (List Char)
  | [] => [[]]
  | c :: rest =>
    match splitLines rest with
    | [] => [[c]]
    | l :: ls => if c = '\n' then [] :: l :: ls else (c :: l) :: ls

/-- Join lines by line breaks. -/
def joinLines : List (List Char) → List Char
  | [] => []
  | [l] => l
  | l :: ls => l ++ '\n' :: joinLines ls

/-- Split at the last blank line, that is the last `"\n\n"`. -/
def splitLastBlank : List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest =>
    match splitLastBlank rest with
    | some q => some (c :: q.1, q.2)
    | none =>
      match c :: rest with
      | '\n' :: '\n' :: r => some ([], r)
      | _ => none

def compartmentChars (rows : List String) : List Char := joinLines (rows.map String.toList)

/-- The rows of one compartment; the empty text is an empty compartment. -/
def compartmentLines (part : List Char) : List String :=
  if part.isEmpty then [] else (splitLines part).map String.ofList

/-- The label text of a class: three compartments joined by blank lines. -/
def Table.chars (t : Table) : List Char :=
  compartmentChars t.head ++ '\n' :: '\n' :: (compartmentChars t.attributes ++
    '\n' :: '\n' :: compartmentChars t.methods)

/-- Recover the compartments of a class label; a label with fewer than two blank lines is not a
class label. -/
def tableOfChars (cs : List Char) : Option Table := do
  let (methods, rest) ← (splitLastBlank cs).map fun q => (q.2, q.1)
  let (attributes, head) ← (splitLastBlank rest).map fun q => (q.2, q.1)
  pure ⟨(splitLines head).map String.ofList, compartmentLines attributes,
    compartmentLines methods⟩

def tableOfText (text : String) : Option Table := tableOfChars text.toList

/-! ### Size -/


/-- The metric of compartment `index`: the cell metric in the cell profile; in the vector profile
the heading (compartment 0) is label text and the member compartments are body text. -/
def compartmentMetric (profile : Profile) (index : Nat) (fontFamily : Bool := false) :
    Except LayoutError Measure.Metric :=
  match profile, index with
  | .cell, _ => pure Measure.Metric.cell
  | .vector, 0 => Measure.Role.label.metric fontFamily
  | .vector, _ => Measure.Role.body.metric fontFamily

/-- The lines of one row, wrapped without a width limit; a row with no line keeps one empty line. -/
def rowLines (metric : Measure.Metric) (row : String) : Except LayoutError (List Measure.Line) :=
  match Common.unwrapped metric row with
  | .error e => .error e
  | .ok lines => .ok (if lines.isEmpty then [⟨[], [], 0⟩] else lines)

/-- The lines of the rows of one compartment, in row order; the first failing row stops it. -/
def measureCompartment (metric : Measure.Metric) :
    List String → Except LayoutError (List Measure.Line)
  | [] => .ok []
  | row :: rows =>
    match rowLines metric row with
    | .error e => .error e
    | .ok lines =>
      match measureCompartment metric rows with
      | .error e => .error e
      | .ok rest => .ok (lines ++ rest)

/-- The measured lines of the heading, attribute, and method compartments, measured in order. -/
def measureTable (profile : Profile) (t : Table) (fontFamily : Bool := false) :
    Except LayoutError (List (List Measure.Line)) :=
  match compartmentMetric profile 0 fontFamily with
  | .error e => .error e
  | .ok m0 =>
    match measureCompartment m0 t.head with
    | .error e => .error e
    | .ok head =>
      match compartmentMetric profile 1 fontFamily with
      | .error e => .error e
      | .ok m1 =>
        match measureCompartment m1 t.attributes with
        | .error e => .error e
        | .ok attributes =>
          match compartmentMetric profile 2 fontFamily with
          | .error e => .error e
          | .ok m2 =>
            match measureCompartment m2 t.methods with
            | .error e => .error e
            | .ok methods => .ok [head, attributes, methods]

/-- The widest line of one compartment, 0 for none. -/
def compartmentWidth (lines : List Measure.Line) : Int :=
  lines.foldl (fun w l => max w l.width) 0

/-- Widest line of any compartment, no padding. -/
def tableWidth (compartments : List (List Measure.Line)) : Int :=
  compartments.foldl (fun w c => max w (compartmentWidth c)) 0

/-- An empty compartment keeps one row. -/
def compartmentHeight {α : Type} (lineH : Int) (compartment : List α) : Int :=
  (max 1 compartment.length : Int) * lineH

/-- Sum of compartment heights. -/
def tableHeight {α : Type} (lineH : Int) : List (List α) → Int
  | [] => 0
  | c :: cs => compartmentHeight lineH c + tableHeight lineH cs

/-- A size in the int32 range, else an overflow. -/
def checkSize (width height : Int) : Except LayoutError Size :=
  if I32_MAX < width ∨ I32_MAX < height then .error .overflow else .ok ⟨width, height⟩

/-- class-051 and class-052: widest line plus twice the padding, the compartment heights, one
separator between compartments, and two border rows in the cell profile. -/
def tableSize (profile : Profile) (compartments : List (List Measure.Line)) :
    Except LayoutError Size :=
  checkSize (tableWidth compartments + 2 * LayoutConst.class_padding.get profile)
    (tableHeight (LayoutConst.line_h.get profile) compartments +
      ((compartments.length : Int) - 1) * LayoutConst.class_separator.get profile +
      (if profile = .cell then 2 else 0))

def classSize (profile : Profile) (t : Table) (fontFamily : Bool := false) : Except LayoutError Size :=
  match measureTable profile t fontFamily with
  | .error e => .error e
  | .ok compartments => tableSize profile compartments

private def countedTable (text : String) (counts : List Int) : Option Table := do
  let [h, a, m] := counts | none
  guard (0 < h && 0 ≤ a && 0 ≤ m)
  let rows := text.splitOn "\n"
  let attributes := rows.drop (h.toNat + 1)
  let methods := attributes.drop (max 1 a.toNat + 1)
  let t : Table := ⟨rows.take h.toNat, attributes.take a.toNat, methods.take m.toNat⟩
  guard (t.chars == text.toList)
  return t

def boxTable (m : Model) (b : ModelBox) : Option Table := do
  guard (b.role == .node && b.shape == "classBox")
  let text := modelBoxText m b
  match m.regionSets.find? (fun r =>
      r.parent ≥ 0 && m.boxes[r.parent.toNat]?.map (·.id) == some b.id) with
  | some r => countedTable text r.regions
  | none => tableOfText text

/-- The size handed to the family for each class box; the family minimum applies. -/
def classSizes (m : Model) : Except LayoutError (List (String × Size)) :=
  m.boxes.filterMapM fun b => do
    match boxTable m b with
    | none => pure none
    | some t =>
      let size ← classSize m.options.profile t m.options.fontFamily
      let minW := LayoutConst.node_min_w.get m.options.profile
      let minH := LayoutConst.node_min_h.get m.options.profile
      pure (some (b.id, ⟨max size.w minW, max size.h minH⟩))

def sceneMarker (name : String) : String :=
  if name == "none" then "" else name

def isMultLabel (routes : List ModelRoute) (l : ModelLabel) : Bool :=
  routes.any fun r =>
    l.owner == r.id && (l.id == r.id ++ ".start" || l.id == r.id ++ ".end")

def routeHasMult (labels : List ModelLabel) (routeId : String) : Bool :=
  labels.any fun l =>
    l.owner == routeId && (l.id == routeId ++ ".start" || l.id == routeId ++ ".end")

def hasAnyMult (m : Model) : Bool :=
  m.labels.any (isMultLabel m.routes)

def edgeOptions (labels : List ModelLabel) (r : ModelRoute) : Layered.EdgeOptions :=
  let minLen : Int := if routeHasMult labels r.id then 2 else 1
  ⟨sceneMarker r.markerStart, sceneMarker r.markerEnd, r.stroke, minLen⟩

def input (m : Model) (sizes : List (String × Size)) : Layered.Input :=
  { kind := m.kind
    boxes := m.boxes
    routes := m.routes
    texts := m.boxes.map (modelBoxText m)
    edges := m.routes.map (edgeOptions m.labels)
    labels := if hasAnyMult m then m.labels.filter (fun l => !isMultLabel m.routes l) else m.labels
    fixedSizes := sizes }

/-! ### Drawing -/

/-- Top of each compartment's text: the first at `y`, then one separator below each bottom. -/
def tops {α : Type} (lineH separator : Int) : Int → List (List α) → List Int
  | _, [] => []
  | y, c :: cs => y :: tops lineH separator (y + compartmentHeight lineH c + separator) cs

/-- The text role of compartment `index`: the heading is a label, the members are body text. -/
def compartmentRole (index : Nat) : TextRole := if index = 0 then .label else .body

/-- The left-aligned text of one compartment, whose top is `q.1`. -/
def compartmentText (padding lineH : Int) (rect : Rect) (q : Int × List Measure.Line)
    (index : Nat) : Primitive :=
  .text { rect := ⟨rect.x + padding, q.1, rect.w - 2 * padding, compartmentHeight lineH q.2⟩
          role := compartmentRole index
          size := 14
          align := .start
          style := "text"
          lines := q.2.map fun l => [⟨String.ofList l.text, false, false⟩] }

/-- The drawing of a class: the frame, one rule between neighbouring compartments, and one
text per compartment. The cell profile insets the table by its border rows. -/
def classPrimitives (profile : Profile) (rect : Rect) (compartments : List (List Measure.Line)) :
    List Primitive :=
  let padding := LayoutConst.class_padding.get profile
  let separator := LayoutConst.class_separator.get profile
  let lineH := LayoutConst.line_h.get profile
  let top := if profile = .cell then rect.y + 1 else rect.y
  let right := if profile = .cell then rect.x + rect.w - 1 else rect.x + rect.w
  let ys := tops lineH separator top compartments
  [.rect rect { style := "node" }] ++
  ys.tail.map (fun y =>
    .polyline [⟨rect.x, y - separator⟩, ⟨right, y - separator⟩] 0 { style := "rule" }) ++
  (ys.zip compartments).zipIdx.map fun x => compartmentText padding lineH rect x.1 x.2

def noteStyle : Primitive → Primitive
  | .rect r paint => .rect r { paint with style := "note" }
  | item => item

private def whitespaceChar (c : Char) : Bool :=
  match c.val.toNat with
  | 9 | 10 | 11 | 12 | 13 | 32 | 133 | 160 | 1680
  | 8192 | 8193 | 8194 | 8195 | 8196 | 8197 | 8198 | 8199 | 8200 | 8201 | 8202
  | 8232 | 8233 | 8239 | 8287 | 12288 => true
  | _ => false

private def blankText (text : String) : Bool :=
  text.toList.all whitespaceChar

/-- Replace the drawing of one class box and restyle note frames. -/
def decorateGroup (m : Model) (s : Scene) (group : Group) : Except LayoutError Group :=
  match m.boxes.find? (fun b => b.id == group.owner),
      s.boxes.find? (fun b => b.id == group.owner) with
  | some b, some placed =>
    match boxTable m b with
    | some t =>
      if group.role = .node then
        match measureTable m.options.profile t m.options.fontFamily with
        | .error e => .error e
        | .ok compartments =>
          .ok { group with items := classPrimitives m.options.profile placed.rect compartments }
      else .ok group
    | none =>
      if b.role = .node ∧ group.role = .node then
        .ok { group with items := group.items.map noteStyle }
      else .ok group
  | _, _ => .ok group

/-- Replace the drawing of class boxes and restyle note frames. -/
def decorate (m : Model) (s : Scene) : Except LayoutError Scene :=
  match s.items.mapM (decorateGroup m s) with
  | .error e => .error e
  | .ok items => .ok { s with items := items }

/-! ### Endpoint multiplicities -/

private def multCandidates (profile : Profile) (tip adj : Point) (marker : String) (tw th : Int) :
    List (Int × Int) :=
  let hasMarker := !marker.isEmpty
  match profile with
  | .vector =>
    let baseAlong : Int := if !hasMarker then 256 else if marker == "lollipop" then 896 else 640
    let stepAlong : Int := 512
    if adj.y == tip.y then
      let rightward := decide (adj.x ≥ tip.x)
      ([0, 1, 2, 3] : List Int).flatMap fun k =>
        let off := baseAlong + k * stepAlong
        let x := if rightward then tip.x + off else tip.x - off - tw
        [(x, tip.y - 256 - th), (x, tip.y + 256), (x, tip.y - 512 - th), (x, tip.y + 512)]
    else
      let downward := decide (adj.y ≥ tip.y)
      ([0, 1, 2, 3] : List Int).flatMap fun k =>
        let off := baseAlong + k * stepAlong
        let y := if downward then tip.y + off else tip.y - off - th
        [(tip.x + 256, y), (tip.x - 256 - tw, y), (tip.x + 512, y), (tip.x - 512 - tw, y)]
  | .cell =>
    let baseAlong : Int := if hasMarker then 1 else 0
    let stepAlong : Int := 1
    if adj.y == tip.y then
      let rightward := decide (adj.x ≥ tip.x)
      ([0, 1, 2, 3] : List Int).flatMap fun k =>
        let off := baseAlong + k * stepAlong
        let x := if rightward then tip.x + off else tip.x - off - tw
        [(x, tip.y - th), (x, tip.y + 1), (x, ty := tip.y, ty - 1 - th), (x, tip.y + 2)]
    else
      let downward := decide (adj.y ≥ tip.y)
      ([0, 1, 2, 3] : List Int).flatMap fun k =>
        let off := baseAlong + k * stepAlong
        let y := if downward then tip.y + off else tip.y - off - th
        [(tip.x + 1, y), (tip.x - 1 - tw, y), (tip.x + 2, y), (tip.x - 2 - tw, y)]

private def multHardOk (boxes : List Box) (labels : List SceneLabel)
    (x y w h pad : Int) : Bool :=
  decide (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ w ∧ 0 ≤ h ∧ x + w ≤ I32_MAX ∧ y + h ≤ I32_MAX) &&
  boxes.all (fun b =>
    let bx := b.rect.x; let by_ := b.rect.y; let bw := b.rect.w; let bh := b.rect.h
    let disj := decide (x + w ≤ bx ∨ bx + bw ≤ x ∨ y + h ≤ by_ ∨ by_ + bh ≤ y)
    if b.exclusive then disj
    else if b.role == "group" then
      disj || decide (bx < x ∧ x + w < bx + bw ∧ by_ < y ∧ y + h < by_ + bh)
    else true) &&
  labels.all (fun l =>
    if decide (l.rect.w ≤ 0 ∨ l.rect.h ≤ 0) then true
    else
      let lx := l.rect.x; let ly := l.rect.y; let lw := l.rect.w; let lh := l.rect.h
      decide (x + w + pad ≤ lx ∨ lx + lw + pad ≤ x ∨ y + h ≤ ly ∨ ly + lh ≤ y))

private def multLabelCollision (l : SceneLabel) (x y w h pad : Int) : Bool :=
  let lx := l.rect.x; let ly := l.rect.y; let lw := l.rect.w; let lh := l.rect.h
  decide !(x + w + pad ≤ lx ∨ lx + lw + pad ≤ x ∨ y + h ≤ ly ∨ ly + lh ≤ y)

private def multFallbackY (boxes : List Box) (labels : List SceneLabel)
    (fx tw th pad : Int) : Nat → Int → Option Int
  | 0, _ => none
  | fuel + 1, fy =>
    if multHardOk boxes labels fx fy tw th pad then some fy
    else
      let bottoms := labels.filterMap fun l =>
        if l.rect.w ≤ 0 ∨ l.rect.h ≤ 0 ∨ !multLabelCollision l fx fy tw th pad then none
        else
          let bottom := l.rect.y + l.rect.h
          if fy < bottom then some bottom else none
      match bottoms with
      | [] => none
      | first :: rest => multFallbackY boxes labels fx tw th pad fuel (rest.foldl max first)

private def multWireOk (profile : Profile) (routes : List Route) (x y w h : Int) : Bool :=
  if decide (w ≤ 0 ∨ h ≤ 0) then true
  else
    let x1 := if profile == .cell then x + w - 1 else x + w
    let y1 := if profile == .cell then y + h - 1 else y + h
    routes.all fun rt =>
      (rt.points.zip rt.points.tail).all fun (a, b) =>
        let sx0 := min a.x b.x; let sx1 := max a.x b.x
        let sy0 := min a.y b.y; let sy1 := max a.y b.y
        decide (sx1 < x ∨ x1 < sx0 ∨ sy1 < y ∨ y1 < sy0)

private def chooseMultRect (profile : Profile) (canvas : Size) (boxes : List Box)
    (routes : List Route) (labels : List SceneLabel) (tip adj : Point) (marker : String)
    (tw th pad : Int) : Except LayoutError Rect :=
  let cands := multCandidates profile tip adj marker tw th
  match cands.find? (fun c => multHardOk boxes labels c.1 c.2 tw th pad &&
      multWireOk profile routes c.1 c.2 tw th) with
  | some c => .ok ⟨c.1, c.2, tw, th⟩
  | none =>
    match (if profile == .vector then
        cands.find? (fun c => multHardOk boxes labels c.1 c.2 tw th pad)
      else none) with
    | some c => .ok ⟨c.1, c.2, tw, th⟩
    | none =>
      let maxRight := boxes.foldl (fun m b => max m (b.rect.x + b.rect.w)) canvas.w
      let fx := maxRight + pad
      match multFallbackY boxes labels fx tw th pad (labels.length + 1) (max 0 tip.y) with
      | some fy => .ok (Rect.mk fx fy tw th)
      | none => .error .overflow

private def appendEdgeText (routeId : String) (textItem : Primitive) (groups : List Group) :
    List Group :=
  groups.map fun g =>
    if g.role == .edge && g.owner == routeId then { g with items := g.items ++ [textItem] }
    else g

def placeOneMult (m : Model) (metric : Measure.Metric) (lineH pad : Int) (baseCanvas : Size) (s : Scene)
    (l : ModelLabel) : Except LayoutError Scene :=
  match m.routes.find? (fun r => l.owner == r.id &&
      (l.id == r.id ++ ".start" || l.id == r.id ++ ".end")) with
  | none => .ok s
  | some mr =>
    if blankText l.text then .ok s
    else
      match Common.unwrapped metric l.text with
      | .error e => .error e
      | .ok measured =>
        if measured.isEmpty then .ok s
        else
          let tw := Common.widest measured
          let th := (max 1 measured.length : Int) * lineH
          match s.routes.find? (fun r => r.id == mr.id) with
          | none => .ok s
          | some pr =>
            if pr.points.length < 2 then .ok s
            else
              let isStart := l.id == mr.id ++ ".start"
              let last := pr.points.length - 1
              let tip := if isStart then pr.points.getD 0 default else pr.points.getD last default
              let adj := if isStart then pr.points.getD 1 default else pr.points.getD (last - 1) default
              let marker := sceneMarker (if isStart then mr.markerStart else mr.markerEnd)
              match chooseMultRect m.options.profile baseCanvas s.boxes s.routes s.labels
                  tip adj marker tw th pad with
              | .error e => .error e
              | .ok chosen =>
                let cw := max s.canvas.w (chosen.x + chosen.w + pad)
                let ch := max s.canvas.h (chosen.y + chosen.h + pad)
                if I32_MAX < cw ∨ I32_MAX < ch then .error .overflow
                else
                  let newLabel : SceneLabel := {
                    id := l.id, owner := l.owner, text := l.text, rect := chosen,
                    lines := measured.map (fun ml => String.ofList ml.text) }
                  let newText : Primitive := .text {
                    rect := chosen, role := .label, size := 14, align := .middle, style := "text",
                    lines := measured.map (fun ml => [⟨String.ofList ml.text, false, false⟩]) }
                  .ok { s with
                    canvas := ⟨cw, ch⟩
                    labels := s.labels ++ [newLabel]
                    items := appendEdgeText mr.id newText s.items }

def placeMultList (m : Model) (metric : Measure.Metric) (lineH pad : Int) (baseCanvas : Size) :
    Scene → List ModelLabel → Except LayoutError Scene
  | s, [] => .ok s
  | s, l :: rest =>
    match placeOneMult m metric lineH pad baseCanvas s l with
    | .error e => .error e
    | .ok s1 => placeMultList m metric lineH pad baseCanvas s1 rest

def checkedMult (s : Scene) : Except LayoutError Scene :=
  if Validator.check s.layoutDump then .ok s else .error .domain

def placeMultiplicities (m : Model) (s : Scene) : Except LayoutError Scene :=
  if hasAnyMult m then
    match Common.labelMetric m.options.profile m.options.fontFamily with
    | .error e => .error e
    | .ok metric =>
      let lineH := LayoutConst.line_h.get m.options.profile
      let pad : Int := if m.options.profile == .cell then 1 else 256
      match placeMultList m metric lineH pad s.canvas s m.labels with
      | .error e => .error e
      | .ok placed => checkedMult placed
  else .ok s

def routeMarkers (m : Model) : List RouteMarkers :=
  m.routes.map fun r => ⟨r.id, sceneMarker r.markerStart, sceneMarker r.markerEnd⟩

/-- Adapter entrypoint: the family runs only on an admissible input (nonempty box
ids, no box id naming a route id, exclusive fixed-size boxes, positive fixed sizes);
otherwise `.error (.geometry .domain)`. -/
def layout (m : Model) : Except LayoutFailure Layered.FamilyResult :=
  match classSizes m with
  | .error e => .error (.geometry e)
  | .ok sizes =>
    match Layered.admit (input m sizes) (Layered.layoutFamily (input m sizes) m.options) with
    | .error e => .error e
    | .ok result =>
      match decorate m (result.scene.projectCellAttachments (routeMarkers m)) with
      | .error e => .error (.geometry e)
      | .ok decorated =>
        match placeMultiplicities m decorated with
        | .error e => .error (.geometry e)
        | .ok scene => .ok { result with scene := scene }

end Class
end Kinds
end Elegant
