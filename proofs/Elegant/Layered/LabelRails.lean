import Elegant.Layered.Normalize
import Std.Data.HashSet.Lemmas

set_option autoImplicit false

namespace Elegant.Layered.CoordsImpl

private structure RailGeometry where
  nodes : Array ProperNode
  chains : Array (List Nat)
  centers : Array Int
  fixed : Std.HashSet Nat
  single : Std.HashSet Nat
  incident : Array (List ProperEdge)
  right : Int

private def railGeometry (p : Proper) (layers : List (List Nat)) (xs : List Int) : RailGeometry :=
  let centers := xs.toArray
  let fixed := Std.HashSet.ofList (layers.flatMap List.dropLast)
  let single := Std.HashSet.ofList (layers.filterMap (fun l => match l with
    | [v] => some v
    | _ => none))
  let eligible := !p.nodes.any (fun n => n.node.border != 0 || n.node.loopExtent != 0) &&
    p.nodes.any (fun n => decide (0 < n.node.fanGap))
  let incident := if !eligible then #[] else
    p.edges.foldl (fun idx e =>
      (idx.modify e.tail (fun es => e :: es)).modify e.head (fun es => e :: es))
      (Array.replicate p.nodes.length ([] : List ProperEdge))
  let right := (p.nodes.zipIdx).foldl (fun acc q =>
    if q.1.dummy then acc
    else max acc (centers[q.2]?.getD 0 + q.1.node.w - Int.fdiv q.1.node.w 2)) 0
  ⟨p.nodes.toArray, p.chains.toArray, centers, fixed, single, incident, right⟩

private def railReach (g : RailGeometry) (i : Nat) : Int :=
  match g.nodes[i]? with
  | some nd =>
    if nd.node.centerPort then 0
    else max 0 (Int.fdiv nd.node.w 2 - max 1 (Int.fdiv nd.node.w 8))
  | none => 0

private def labelOffset (g : RailGeometry) (v : Nat) : Int :=
  if g.fixed.contains v then 0
  else match g.nodes[v]? with
  | none => 0
  | some nd =>
    if nd.node.border ≠ 0 ∨ nd.label = false ∨ nd.node.railBias ≤ 0 then 0
    else
      let bias := nd.node.railBias
      match nd.edge.bind (fun e => g.chains[e]?) with
      | some [a, m, b] =>
        if m = v ∧ g.centers[a]? = g.centers[v]? ∧ g.centers[b]? = g.centers[v]? then
          max bias (Int.fdiv nd.node.w 2 - min (railReach g a) (railReach g b))
        else bias
      | _ => bias

def fitJunction (left w limit gap : Int) (k : Nat) (gutter : Int) : Int :=
  let hi := left + w - max 1 (Int.fdiv w 8)
  let dx := gutter - hi
  let previous := left + Int.fdiv (((k : Int) - 1) * w) ((k : Int) + 1)
  if 0 < dx ∧ dx ≤ w - Int.fdiv w 2 ∧ left + w + dx ≤ limit ∧ gap ≤ hi - previous then dx
  else 0

theorem fitJunction_bounds {left w limit gap gutter : Int} {k : Nat}
    (h : fitJunction left w limit gap k gutter ≠ 0) :
    let dx := fitJunction left w limit gap k gutter
    0 < dx ∧ dx ≤ w - Int.fdiv w 2 ∧ left + w + dx ≤ limit ∧
      left + dx + w - max 1 (Int.fdiv w 8) = gutter ∧
      gap ≤ gutter - (left + dx + Int.fdiv (((k : Int) - 1) * w) ((k : Int) + 1)) := by
  unfold fitJunction at h ⊢
  dsimp only at h ⊢
  split at h <;> rename_i hfit
  · rw [ite_eq_left hfit]
    exact ⟨hfit.1, hfit.2.1, hfit.2.2.1, by omega, by omega⟩
  · exact False.elim (h rfl)

private def adjacentGutter (g : RailGeometry) (v : Nat) (e : ProperEdge) : Option Int := do
  let u := if e.tail = v then e.head else e.tail
  let n ← g.nodes[u]?
  if !n.label || n.node.railBias ≤ 0 then none
  else some (g.centers[u]?.getD 0 + max 0 (labelOffset g u) - Int.fdiv n.node.w 2)

private def terminalShift (g : RailGeometry) (v : Nat) (nd : ProperNode) : Int :=
  if nd.dummy || nd.node.centerPort || nd.node.h ≤ 0 || nd.node.fanGap ≤ 0 ||
      !g.single.contains v then 0
  else
    let edges := g.incident[v]?.getD []
    if edges.length < 2 || !(edges.all (fun e => e.tail == v) || edges.all (fun e => e.head == v)) then 0
    else
      let w := nd.node.w
      let left := g.centers[v]?.getD 0 - Int.fdiv w 2
      let lo := left + max 1 (Int.fdiv w 8)
      let hi := left + w - max 1 (Int.fdiv w 8)
      match edges.mapM (adjacentGutter g v) with
      | none => 0
      | some rails => match rails.filter (fun x => decide (lo ≤ x)) with
        | [x] => if hi < x then fitJunction left w g.right nd.node.fanGap edges.length x else 0
        | _ => 0

private def railOffset (g : RailGeometry) (v : Nat) : Int :=
  if g.fixed.contains v then 0
  else match g.nodes[v]? with
  | none => 0
  | some nd =>
    if nd.node.border ≠ 0 then 0
    else if nd.label then labelOffset g v else terminalShift g v nd

def biasRails (p : Proper) (layers : List (List Nat)) (xs : List Int) : List Int :=
  let g := railGeometry p layers xs
  (List.range xs.length).map fun v =>
    g.centers[v]?.getD 0 + max 0 (railOffset g v)

theorem biasRails_length {p : Proper} {layers : List (List Nat)} {xs : List Int} :
    (biasRails p layers xs).length = xs.length := by
  simp [biasRails]

private theorem biasRails_getD {p : Proper} {layers : List (List Nat)} {xs : List Int} {v : Nat}
    (hv : v < xs.length) :
    (biasRails p layers xs).getD v 0 =
      xs.getD v 0 + max 0 (railOffset (railGeometry p layers xs) v) := by
  simp [biasRails, List.getD_eq_getElem?_getD, List.getElem?_range hv, railGeometry]

private theorem biasRails_absent {p : Proper} {layers : List (List Nat)} {xs : List Int}
    {v : Nat} (hv : ¬ v < xs.length) :
    (biasRails p layers xs).getD v 0 = xs.getD v 0 := by
  have hx : xs[v]? = none := List.getElem?_eq_none (by omega)
  have hy : (biasRails p layers xs)[v]? = none :=
    List.getElem?_eq_none (by rw [biasRails_length]; omega)
  simp [List.getD_eq_getElem?_getD, hx, hy]

theorem biasRails_ge (p : Proper) (layers : List (List Nat)) (xs : List Int) (v : Nat) :
    xs.getD v 0 ≤ (biasRails p layers xs).getD v 0 := by
  by_cases hv : v < xs.length
  · rw [biasRails_getD hv]
    exact Int.le_add_of_nonneg_right (Int.le_max_left _ _)
  · rw [biasRails_absent hv]
    exact Int.le_refl _

theorem biasRails_border {p : Proper} {layers : List (List Nat)} {xs : List Int} {v : Nat}
    {nd : ProperNode} (hs : p.nodes[v]? = some nd) (hb : nd.node.border ≠ 0) :
    (biasRails p layers xs).getD v 0 = xs.getD v 0 := by
  by_cases hv : v < xs.length
  · rw [biasRails_getD hv]
    have hn : (railGeometry p layers xs).nodes[v]? = some nd := by
      simpa [railGeometry] using hs
    simp [railOffset, hn, hb]
  · exact biasRails_absent hv

theorem biasRails_adjacent {p : Proper} {layers : List (List Nat)} {xs : List Int}
    (layer : List Nat) (hl : layer ∈ layers) (i a b : Nat)
    (ha : layer[i]? = some a) (hb : layer[i + 1]? = some b) :
    xs.getD b 0 - xs.getD a 0 ≤
      (biasRails p layers xs).getD b 0 - (biasRails p layers xs).getD a 0 := by
  have hlen := (List.getElem?_eq_some_iff.mp hb).1
  have hm : layer.dropLast[i]? = some a := by
    rw [List.getElem?_dropLast, ite_eq_left (by omega)]
    exact ha
  have hfixed : (railGeometry p layers xs).fixed.contains a = true := by
    apply Std.HashSet.contains_iff_mem.mpr
    apply Std.HashSet.mem_ofList.mpr
    exact List.contains_iff_mem.mpr
      (List.mem_flatMap.mpr ⟨layer, hl, List.mem_of_getElem? hm⟩)
  have haeq : (biasRails p layers xs).getD a 0 = xs.getD a 0 := by
    by_cases hv : a < xs.length
    · rw [biasRails_getD hv]
      simp [railOffset, hfixed]
    · exact biasRails_absent hv
  have hbge := biasRails_ge p layers xs b
  omega

end Elegant.Layered.CoordsImpl
