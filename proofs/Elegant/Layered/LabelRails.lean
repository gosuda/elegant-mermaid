import Elegant.Layered.Normalize
import Std.Data.HashSet.Lemmas

set_option autoImplicit false

namespace Elegant.Layered.CoordsImpl

private structure RailGeometry where
  nodes : Array ProperNode
  chains : Array (List Nat)
  centers : Array Int
  fixed : Std.HashSet Nat

private def railGeometry (p : Proper) (layers : List (List Nat)) (xs : List Int) : RailGeometry :=
  ⟨p.nodes.toArray, p.chains.toArray, xs.toArray, Std.HashSet.ofList (layers.flatMap List.dropLast)⟩

private def railReach (g : RailGeometry) (i : Nat) : Int :=
  match g.nodes[i]? with
  | some nd =>
    if nd.node.centerPort then 0
    else max 0 (Int.fdiv nd.node.w 2 - max 1 (Int.fdiv nd.node.w 8))
  | none => 0

private def railOffset (g : RailGeometry) (v : Nat) : Int :=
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
