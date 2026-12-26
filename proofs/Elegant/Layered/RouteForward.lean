import Elegant.Layered.RoutePortsB

set_option autoImplicit false

namespace Elegant
namespace Layered
namespace RouteImpl

local macro "geo_omega" : tactic => `(tactic| (dsimp only [Geo.rect]; omega))

theorem range_miss {G : Geo} {u v : Nat} {P Q : Point}
    (hap : G.left u + G.wid u ≤ G.left v ∨ G.left v + G.wid v ≤ G.left u)
    (hP : G.left u ≤ P.x ∧ P.x ≤ G.left u + G.wid u)
    (hQ : G.left u ≤ Q.x ∧ Q.x ≤ G.left u + G.wid u) :
    Polyline.segMisses P Q (G.rect v) := by
  rcases hap with h | h
  · apply miss_left
    geo_omega
  · apply miss_right
    geo_omega

theorem bottomEdge_hseg_miss {G : Geo} {n K : Nat} (hG : G.Ok n K) {u v : Nat} (hu : u < n)
    (hv : v < n) (hne : v ≠ u) (hpos : 0 < G.hv v) {a b : Int}
    (ha : G.left u ≤ a ∧ a ≤ G.left u + G.wid u)
    (hb : G.left u ≤ b ∧ b ≤ G.left u + G.wid u) :
    Polyline.segMisses ⟨a, G.yv u + G.hv u⟩ ⟨b, G.yv u + G.hv u⟩ (G.rect v) := by
  have bu := hG.band u hu
  have bv := hG.band v hv
  have hKu := hG.rk_lt u hu
  have hKv := hG.rk_lt v hv
  have hvn := hG.hv_nn v hv
  have hun := hG.hv_nn u hu
  rcases Nat.lt_trichotomy (G.rk v) (G.rk u) with hlt | heq | hgt
  · have hm := hG.mono _ _ hlt hKu
    apply miss_below
    geo_omega
  · by_cases hbt : G.bd u = -2
    · apply miss_above
      have := hG.top_y hu hv hbt heq.symm
      geo_omega
    · exact range_miss (hG.range_apart hu hv heq.symm (Ne.symm hne) hbt hpos) ha hb
  · have hm := hG.mono _ _ hgt hKv
    apply miss_above
    geo_omega

theorem run_vseg_miss {G : Geo} {n K : Nat} (hG : G.Ok n K) {t v : Nat} (ht : t < n)
    (hv : v < n) (hne : v ≠ t) (hrk : G.rk v = G.rk t) (hpos : 0 < G.hv v) {run : Int}
    (hrun : (G.bd t ≠ -2 ∧ G.left t ≤ run ∧ run ≤ G.left t + G.wid t) ∨
      (G.bd t = -2 ∧ run = G.left t)) (ya yb : Int) :
    Polyline.segMisses ⟨run, ya⟩ ⟨run, yb⟩ (G.rect v) := by
  have nf := hG.nonframe hv hpos
  rcases hrun with ⟨hnt, hr⟩ | ⟨hbt, rfl⟩
  · exact range_miss (hG.range_apart ht hv hrk.symm (Ne.symm hne) hnt hpos) hr hr
  · rcases hG.top_clear t v ht hv hbt hrk hne nf.1 nf.2 hpos with h | h
    · apply miss_right
      geo_omega
    · apply miss_left
      geo_omega

theorem junction_miss {G : Geo} {n K : Nat} (hG : G.Ok n K) {d v : Nat} (hd : d < n)
    (hv : v < n) (hvd : v ≠ d) (hnt : G.bd d ≠ -2) (hpos : 0 < G.hv v) {tx sx : Int}
    (h1 : G.left d ≤ tx ∧ tx ≤ G.left d + G.wid d)
    (h2 : G.left d ≤ sx ∧ sx ≤ G.left d + G.wid d) :
    Polyline.segMisses ⟨tx, G.yv d⟩ ⟨sx, G.yv d + G.hv d⟩ (G.rect v) := by
  have bd := hG.band d hd
  have bv := hG.band v hv
  have hvn := hG.hv_nn v hv
  have hdn := hG.hv_nn d hd
  have hKv := hG.rk_lt v hv
  have hKd := hG.rk_lt v hv
  rcases Nat.lt_trichotomy (G.rk v) (G.rk d) with hlt | heq | hgt
  · have hm := hG.mono _ _ hlt (hG.rk_lt d hd)
    apply miss_below
    geo_omega
  · exact range_miss (hG.range_apart hd hv heq.symm (Ne.symm hvd) hnt hpos) h1 h2
  · have hm := hG.mono _ _ hgt hKv
    apply miss_above
    geo_omega

theorem piece_miss {G : Geo} {n K : Nat} (hG : G.Ok n K) {t h v : Nat} (ht : t < n)
    (hh : h < n) (hv : v < n) (hrk : G.rk h = G.rk t + 1) (hvt : v ≠ t) (hvh : v ≠ h)
    (hpos : 0 < G.hv v) {sx run tx : Int} (hsx : G.left t ≤ sx ∧ sx ≤ G.left t + G.wid t)
    (hrun : (G.bd t ≠ -2 ∧ G.left t ≤ run ∧ run ≤ G.left t + G.wid t) ∨
      (G.bd t = -2 ∧ run = G.left t))
    (htx : G.left h ≤ tx ∧ tx ≤ G.left h + G.wid h) {pc : List Point}
    (hpc : (pc = [⟨sx, if G.bd t = -2 then G.yv t else G.yv t + G.hv t⟩,
        ⟨run, if G.bd t = -2 then G.yv t else G.yv t + G.hv t⟩, ⟨tx, G.yv h⟩] ∧ run = tx) ∨
      ∃ mid, G.T (G.rk t) + G.H (G.rk t) ≤ mid ∧ mid ≤ G.T (G.rk t + 1) ∧
        pc = [⟨sx, if G.bd t = -2 then G.yv t else G.yv t + G.hv t⟩,
          ⟨run, if G.bd t = -2 then G.yv t else G.yv t + G.hv t⟩, ⟨run, mid⟩, ⟨tx, mid⟩,
          ⟨tx, G.yv h⟩]) :
    pairsAll (fun P Q => Polyline.segMisses P Q (G.rect v)) pc := by
  have hy0 : (⟨sx, if G.bd t = -2 then G.yv t else G.yv t + G.hv t⟩ : Point) =
      ⟨sx, G.yv t + G.hv t⟩ ∧
      (⟨run, if G.bd t = -2 then G.yv t else G.yv t + G.hv t⟩ : Point) =
      ⟨run, G.yv t + G.hv t⟩ := by
    by_cases hb : G.bd t = -2
    · have hflat := hG.frame_flat t ht (Or.inl hb)
      simp only [hb, ↓reduceIte, hflat, Int.add_zero, and_self]
    · simp only [hb, ↓reduceIte]
      exact ⟨trivial, trivial⟩
  have hpc : (pc = [⟨sx, G.yv t + G.hv t⟩, ⟨run, G.yv t + G.hv t⟩, ⟨tx, G.yv h⟩] ∧ run = tx) ∨
      ∃ mid, G.T (G.rk t) + G.H (G.rk t) ≤ mid ∧ mid ≤ G.T (G.rk t + 1) ∧
        pc = [⟨sx, G.yv t + G.hv t⟩, ⟨run, G.yv t + G.hv t⟩, ⟨run, mid⟩, ⟨tx, mid⟩,
          ⟨tx, G.yv h⟩] := by
    rcases hpc with ⟨h1, h2⟩ | ⟨mid, hm1, hm2, h3⟩
    · rw [hy0.1, hy0.2] at h1
      exact Or.inl ⟨h1, h2⟩
    · rw [hy0.1, hy0.2] at h3
      exact Or.inr ⟨mid, hm1, hm2, h3⟩
  have bt := hG.band t ht
  have bh := hG.band h hh
  have bv := hG.band v hv
  have hvn := hG.hv_nn v hv
  have htn := hG.hv_nn t ht
  have hhn := hG.hv_nn h hh
  have hKh := hG.rk_lt h hh
  have hKt := hG.rk_lt t ht
  have hKv := hG.rk_lt v hv
  have hH0 := hG.H_nn (G.rk t) hKt
  have hH1 := hG.H_nn (G.rk h) hKh
  have hstep := hG.mono (G.rk t) (G.rk h) (by omega) hKh
  have hrunr : G.left t ≤ run ∧ run ≤ G.left t + G.wid t := by
    have hw := hG.wid_nn t ht
    rcases hrun with ⟨_, hr⟩ | ⟨_, rfl⟩
    · exact hr
    · omega
  have s1 := bottomEdge_hseg_miss hG ht hv hvt hpos hsx hrunr
  rw [hrk] at bh hH1 hstep
  rcases (by omega : G.rk v < G.rk t ∨ G.rk v = G.rk t ∨ G.rk v = G.rk t + 1 ∨
      G.rk t + 2 ≤ G.rk v) with c | c | c | c
  · have hm := hG.mono _ _ c hKt
    rcases hpc with ⟨rfl, hs⟩ | ⟨mid, hm1, hm2, rfl⟩
    · exact ⟨s1, miss_below (by geo_omega), trivial⟩
    · exact ⟨s1, miss_below (by geo_omega), miss_below (by geo_omega),
        miss_below (by geo_omega), trivial⟩
  · have s2 := run_vseg_miss hG ht hv hvt c hpos hrun
    rw [c] at bv
    rcases hpc with ⟨rfl, hs⟩ | ⟨mid, hm1, hm2, rfl⟩
    · subst hs
      exact ⟨s1, s2 _ _, trivial⟩
    · exact ⟨s1, s2 _ _, miss_below (by geo_omega), miss_below (by geo_omega), trivial⟩
  · rw [c] at bv
    have head : ∀ ya : Int, ya ≤ G.yv v →
        Polyline.segMisses ⟨tx, ya⟩ ⟨tx, G.yv h⟩ (G.rect v) := by
      intro ya hya
      by_cases hbt : G.bd h = -2
      · apply miss_above
        have := hG.top_at h hh hbt
        rw [hrk] at this
        geo_omega
      · exact range_miss (hG.range_apart hh hv (by omega) (Ne.symm hvh) hbt hpos) htx htx
    rcases hpc with ⟨rfl, hs⟩ | ⟨mid, hm1, hm2, rfl⟩
    · subst hs
      exact ⟨s1, head _ (by omega), trivial⟩
    · exact ⟨s1, miss_above (by geo_omega), miss_above (by geo_omega), head _ (by omega),
        trivial⟩
  · have hm := hG.mono (G.rk t + 1) (G.rk v) (by omega) hKv
    rcases hpc with ⟨rfl, hs⟩ | ⟨mid, hm1, hm2, rfl⟩
    · exact ⟨s1, miss_above (by geo_omega), trivial⟩
    · exact ⟨s1, miss_above (by geo_omega), miss_above (by geo_omega),
        miss_above (by geo_omega), trivial⟩

def coordSep (gap : Int) (p : Proper) (a b : Nat) : Int :=
  Int.fdiv (nodeW p a) 2 + Int.fdiv (nodeW p b) 2 + gap

structure CoordFacts (p : Proper) (layers : List (List Nat)) (x y top : List Int) (r : Routing)
    (gap : Int) (rankGap : Nat → Int) (slot : Int) : Prop where
  gap_pos : 1 ≤ gap
  rank_gap_nonneg : ∀ k, 0 ≤ rankGap k
  slot_pos : 1 ≤ slot
  half_slot_le : ∀ k, Int.fdiv slot 2 ≤ rankGap k
  separated : ∀ layer ∈ layers, ∀ (i j a b : Nat), i < j → layer[i]? = some a →
    layer[j]? = some b → ¬ IsFrame p a → ¬ IsFrame p b →
    (0 < nodeH p a ∨ 0 < nodeH p b) → coordSep gap p a b ≤ xAt x b - xAt x a
  frame_flat : ∀ v, IsFrame p v → nodeH p v = 0
  top_at : ∀ (k : Nat) (l : List Nat) (v : Nat), layers[k]? = some l → v ∈ l → IsTop p v →
    yAt y v + nodeH p v ≤ top.getD k 0
  top_clear : ∀ layer ∈ layers, ∀ t v : Nat, t ∈ layer → v ∈ layer → IsTop p t → v ≠ t →
    ¬ IsFrame p v → 0 < nodeH p v →
    leftOf p x v + nodeW p v ≤ leftOf p x t ∨ leftOf p x t ≤ leftOf p x v
  bottom_clear : ∀ layer ∈ layers, ∀ t v : Nat, t ∈ layer → v ∈ layer → IsBottom p t →
    v ≠ t → ¬ IsFrame p v → 0 < nodeH p v →
    leftOf p x t + nodeW p t ≤ leftOf p x v ∨ leftOf p x v + nodeW p v ≤ leftOf p x t
  node_in_band : ∀ (k : Nat) (l : List Nat) (v : Nat), layers[k]? = some l → v ∈ l →
    v < p.nodes.length → rk p.rank v = (k : Int) →
    top.getD k 0 ≤ yAt y v ∧ yAt y v + nodeH p v ≤ top.getD k 0 + layerHeight p l
  band_step : ∀ (k : Nat) (l : List Nat), layers[k]? = some l → k + 1 < layers.length →
    top.getD (k + 1) 0 =
      top.getD k 0 + layerHeight p l + rankGap k + slot * (r.gaps.getD k default).slots

def routeGeo (p : Proper) (layers : List (List Nat)) (x y top : List Int) : Geo where
  rk v := (Elegant.Layered.rk p.rank v).toNat
  left v := xAt x v - Int.fdiv (nodeW p v) 2
  wid v := nodeW p v
  yv v := yAt y v
  hv v := nodeH p v
  bd v := frameKind p v
  T k := top.getD k 0
  H k := (layers.map (layerHeight p)).getD k 0

theorem heights_getD {p : Proper} {layers : List (List Nat)} {k : Nat} {l : List Nat}
    (hk : layers[k]? = some l) : (layers.map (layerHeight p)).getD k 0 = layerHeight p l := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, hk]

theorem foldl_max_ge (f : Nat → Int) :
    ∀ (l : List Nat) (m : Int), m ≤ l.foldl (fun m v => max m (f v)) m
  | [], m => Int.le_refl m
  | a :: l, m => by
    simp only [List.foldl_cons]
    exact Int.le_trans (by omega) (foldl_max_ge f l (max m (f a)))

theorem layerHeight_nonneg (p : Proper) (l : List Nat) : 0 ≤ layerHeight p l :=
  foldl_max_ge (nodeH p) l 0

theorem top_mono {p : Proper} {layers : List (List Nat)} {top : List Int} {r : Routing}
    {rankGap : Nat → Int} {slot : Int} (hrg : ∀ k, 0 ≤ rankGap k) (hsl : 0 ≤ slot)
    (hnn : ∀ k, k + 1 < layers.length → 0 ≤ (r.gaps.getD k default).slots)
    (hstep : ∀ (k : Nat) (l : List Nat), layers[k]? = some l → k + 1 < layers.length →
      top.getD (k + 1) 0 =
        top.getD k 0 + layerHeight p l + rankGap k + slot * (r.gaps.getD k default).slots) :
    ∀ (d k : Nat), k + d + 1 < layers.length →
      top.getD k 0 + (layers.map (layerHeight p)).getD k 0 ≤ top.getD (k + d + 1) 0
  | 0, k, hk => by
    obtain ⟨l, hl⟩ : ∃ l, layers[k]? = some l := ⟨layers[k]'(by omega), List.getElem?_eq_getElem _⟩
    rw [heights_getD hl]
    have := hstep k l hl (by omega)
    have hg := hrg k
    have h2 := Int.mul_nonneg hsl (hnn k (by omega))
    have e0 : k + 0 + 1 = k + 1 := by omega
    rw [e0]
    omega
  | d + 1, k, hk => by
    have ih := top_mono hrg hsl hnn hstep d k (by omega)
    obtain ⟨l, hl⟩ : ∃ l, layers[k + d + 1]? = some l :=
      ⟨layers[k + d + 1]'(by omega), List.getElem?_eq_getElem _⟩
    have h1 := hstep (k + d + 1) l hl (by omega)
    have h2 := Int.mul_nonneg hsl (hnn (k + d + 1) (by omega))
    have hg := hrg (k + d + 1)
    have h3 := layerHeight_nonneg p l
    have e : k + (d + 1) + 1 = k + d + 1 + 1 := by omega
    rw [e, h1]
    omega

theorem same_layer {p : Proper} {layers : List (List Nat)} (hl : layersOk p layers = true)
    {u v : Nat} (hu : u < p.nodes.length) (hv : v < p.nodes.length)
    (h : rk p.rank u = rk p.rank v) :
    ∃ l, l ∈ layers ∧ u ∈ l ∧ v ∈ l := by
  obtain ⟨_, _, _, hcov, _⟩ := layersOk_spec hl
  obtain ⟨lu, hlu, hul, _⟩ := hcov u hu
  obtain ⟨lv, hlv, hvl, _⟩ := hcov v hv
  have h' : (rk p.rank u).toNat = (rk p.rank v).toNat := by rw [h]
  rw [h'] at hlu
  have hleq : lu = lv := Option.some.inj (hlu.symm.trans hlv)
  subst hleq
  exact ⟨lu, List.mem_of_getElem? hlu, hul, hvl⟩

theorem layer_pair_apart {p : Proper} {layers : List (List Nat)} {x y top : List Int}
    {r : Routing} {gap slot : Int} {rankGap : Nat → Int} (hl : layersOk p layers = true)
    (hF : CoordFacts p layers x y top r gap rankGap slot) {u v : Nat}
    (hu : u < p.nodes.length) (hv : v < p.nodes.length) (hrk : rk p.rank u = rk p.rank v)
    (hne : u ≠ v) (hnu : ¬ IsFrame p u) (hnv : ¬ IsFrame p v)
    (hpos : 0 < nodeH p u ∨ 0 < nodeH p v) :
    leftOf p x u + nodeW p u ≤ leftOf p x v ∨ leftOf p x v + nodeW p v ≤ leftOf p x u := by
  obtain ⟨_, hsz, _, _, _⟩ := layersOk_spec hl
  obtain ⟨l, hlm, hul, hvl⟩ := same_layer hl hu hv hrk
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hul
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hvl
  have wu := (hsz u hu).1
  have wv := (hsz v hv).1
  have e : ∀ w : Int, Int.fdiv w 2 = w / 2 := fun w => Int.fdiv_eq_ediv_of_nonneg w (by decide)
  have hg := hF.gap_pos
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · have := hF.separated l hlm i j u v hij hi hj hnu hnv hpos
    unfold coordSep at this
    left
    simp only [leftOf, e] at this ⊢
    omega
  · subst hij
    exact absurd (Option.some.inj (hi.symm.trans hj)) hne
  · have := hF.separated l hlm j i v u hij hj hi hnv hnu hpos.symm
    unfold coordSep at this
    right
    simp only [leftOf, e] at this ⊢
    omega

theorem boxRect_disjoint {p : Proper} {layers : List (List Nat)} {x y top : List Int}
    {r : Routing} {gap slot : Int} {rankGap : Nat → Int} (hl : layersOk p layers = true)
    (hF : CoordFacts p layers x y top r gap rankGap slot) {u v : Nat}
    (hu : u < p.nodes.length) (hv : v < p.nodes.length) (hrk : rk p.rank u = rk p.rank v)
    (hne : u ≠ v) :
    ¬ Rect.meetsInterior ⟨leftOf p x u, yAt y u, nodeW p u, nodeH p u⟩
      ⟨leftOf p x v, yAt y v, nodeW p v, nodeH p v⟩ := by
  by_cases hfu : IsFrame p u
  · have := hF.frame_flat u hfu
    simp only [Rect.meetsInterior]
    omega
  by_cases hfv : IsFrame p v
  · have := hF.frame_flat v hfv
    simp only [Rect.meetsInterior]
    omega
  obtain ⟨_, hsz, _, _, _⟩ := layersOk_spec hl
  have hun := (hsz u hu).2
  have hvn := (hsz v hv).2
  by_cases hpos : 0 < nodeH p u ∨ 0 < nodeH p v
  · have h := layer_pair_apart hl hF hu hv hrk hne hfu hfv hpos
    simp only [Rect.meetsInterior]
    rcases h with h | h <;> omega
  · simp only [Rect.meetsInterior]
    omega

theorem geo_ok_of_layers {p : Proper} {layers : List (List Nat)} {x y top : List Int} {r : Routing}
    {gap slot : Int} {rankGap : Nat → Int} (hl : layersOk p layers = true)
    (hgapnn : ∀ k, k + 1 < layers.length → 0 ≤ (r.gaps.getD k default).slots)
    (hF : CoordFacts p layers x y top r gap rankGap slot) :
    (routeGeo p layers x y top).Ok p.nodes.length layers.length := by
  obtain ⟨_, hsz, hlay, hcov, _⟩ := layersOk_spec hl
  have nonframe : ∀ v : Nat, (routeGeo p layers x y top).bd v ≠ -2 →
      (routeGeo p layers x y top).bd v ≠ 2 → ¬ IsFrame p v := by
    intro v h1 h2 h
    rcases h with h | h
    · exact h1 h
    · exact h2 h
  have rank_eq : ∀ u v : Nat, u < p.nodes.length → v < p.nodes.length →
      (routeGeo p layers x y top).rk u = (routeGeo p layers x y top).rk v →
      rk p.rank u = rk p.rank v := by
    intro u v hu hv h
    obtain ⟨_, _, _, h0⟩ := hcov u hu
    obtain ⟨_, _, _, h1⟩ := hcov v hv
    have h' : (rk p.rank u).toNat = (rk p.rank v).toNat := h
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact (hsz v hv).1
  · intro v hv
    exact (hsz v hv).2
  · intro k hk
    obtain ⟨l, hl⟩ : ∃ l, layers[k]? = some l := ⟨layers[k], List.getElem?_eq_getElem hk⟩
    show 0 ≤ (layers.map (layerHeight p)).getD k 0
    rw [heights_getD hl]
    exact layerHeight_nonneg p l
  · intro v hv
    obtain ⟨l, hl, _, _⟩ := hcov v hv
    exact (List.getElem?_eq_some_iff.mp hl).1
  · intro v hv
    obtain ⟨l, hl, hvl, h0⟩ := hcov v hv
    have := hF.node_in_band _ l v hl hvl hv (by omega)
    show top.getD (rk p.rank v).toNat 0 ≤ yAt y v ∧ yAt y v + nodeH p v ≤
      top.getD (rk p.rank v).toNat 0 + (layers.map (layerHeight p)).getD (rk p.rank v).toNat 0
    rw [heights_getD hl]
    exact this
  · intro k k' hkk hk'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hkk
    exact top_mono hF.rank_gap_nonneg (by have := hF.slot_pos; omega) hgapnn hF.band_step d k hk'
  · intro v _ hb
    exact hF.frame_flat v hb
  · intro u v hu hv h hne h1 h2 h3 h4 hpos
    exact layer_pair_apart hl hF hu hv (rank_eq u v hu hv h) hne (nonframe u h1 h2)
      (nonframe v h3 h4) hpos
  · intro t ht hb
    obtain ⟨l, hl, htl, _⟩ := hcov t ht
    exact hF.top_at _ l t hl htl hb
  · intro t v ht hv hb h hne h1 h2 hpos
    obtain ⟨l, hlm, htl, hvl⟩ := same_layer hl ht hv (rank_eq t v ht hv h.symm)
    exact hF.top_clear l hlm t v htl hvl hb hne (nonframe v h1 h2) hpos
  · intro t v ht hv hb h hne h1 h2 hpos
    obtain ⟨l, hlm, htl, hvl⟩ := same_layer hl ht hv (rank_eq t v ht hv h.symm)
    exact hF.bottom_clear l hlm t v htl hvl hb hne (nonframe v h1 h2) hpos

theorem geo_ok {p : Proper} {layers : List (List Nat)} {x y top : List Int} {r : Routing}
    {gap slot : Int} {rankGap : Nat → Int} (hr : route p layers x = .ok r)
    (hF : CoordFacts p layers x y top r gap rankGap slot) :
    (routeGeo p layers x y top).Ok p.nodes.length layers.length := by
  obtain ⟨hl, _, _, _, _, hgaps, _⟩ := route_spec hr
  apply geo_ok_of_layers hl ?_ hF
  intro k hk
  rw [hgaps, getD_map_range _ _ _ (by omega) _]
  exact numberGap_slots_nonneg _

def FlatDummy (p : Proper) (v : Nat) : Prop :=
  ∃ nd, p.nodes[v]? = some nd ∧ nd.dummy = true ∧ nd.node.h = 0


def ChainNode (p : Proper) (v : Nat) : Prop :=
  ∃ nd, p.nodes[v]? = some nd ∧ nd.dummy = true
def ChainLink (p : Proper) (i j : Nat) : Prop :=
  i < p.edges.length ∧ j < p.edges.length ∧ (edgeAt p i).head = (edgeAt p j).tail ∧
    ChainNode p (edgeAt p j).tail

theorem frameKind_of_chain {p : Proper} {d : Nat} (h : ChainNode p d) : frameKind p d = 0 := by
  obtain ⟨nd, hnd, hd⟩ := h
  simp [frameKind, hnd, hd]

def ProperShape (p : Proper) : Prop := ∀ o, chainRel (ChainLink p) (edgesOf p o)

def IsReal (p : Proper) (v : Nat) : Prop := ∀ nd, p.nodes[v]? = some nd → nd.dummy = false

def boxRect (p : Proper) (x y : List Int) (v : Nat) : Rect :=
  ⟨xAt x v - Int.fdiv (nodeW p v) 2, yAt y v, nodeW p v, nodeH p v⟩

def routePoints (p : Proper) (layers : List (List Nat)) (x y top : List Int) (r : Routing) :
    Except LayoutError (List EdgeRoute) :=
  match NormalizeImpl.defaultSlot with
  | some slot => routePointsWith slot p layers x y top r
  | none => .error .domain

theorem flatDummy_h {p : Proper} {v : Nat} (h : FlatDummy p v) : nodeH p v = 0 := by
  obtain ⟨nd, hnd, _, hh⟩ := h
  simp [nodeH, hnd, hh]

theorem mem_edgesOf {p : Proper} {o i : Nat} (h : i ∈ edgesOf p o) : i < p.edges.length := by
  simp only [edgesOf, List.mem_filter, List.mem_range] at h
  exact h.1

theorem Zipped.imp {α β : Type} {R R' : α → β → Prop} :
    ∀ (l : List α) (ys : List β), (∀ a ∈ l, ∀ b, R a b → R' a b) → Zipped R l ys →
      Zipped R' l ys
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | a :: as, b :: bs, hl, h =>
    ⟨hl a (List.mem_cons_self) b h.1,
      Zipped.imp as bs (fun a' ha' => hl a' (List.mem_cons_of_mem _ ha')) h.2⟩

theorem pieceOf_cases {p : Proper} {slot : Int} {y top heights : List Int} {r : Routing}
    {i : Nat} {pc : List Point} (h : pieceOf p slot y top heights r i = .ok pc) :
    (pc = [pieceStart p y r i, ⟨runOf r i, (pieceStart p y r i).y⟩, pieceEnd p y r i] ∧
      runOf r i = r.targetX.getD i 0) ∨
    (pc = [pieceStart p y r i, ⟨runOf r i, (pieceStart p y r i).y⟩,
        ⟨runOf r i, midOf p slot top heights r i⟩,
        ⟨r.targetX.getD i 0, midOf p slot top heights r i⟩, pieceEnd p y r i] ∧
      runOf r i ≠ r.targetX.getD i 0) := by
  unfold pieceOf at h
  split at h
  · simp at h
  · split at h
      · next hx =>
        simp only [Except.ok.injEq] at h
        exact Or.inl ⟨h.symm, hx⟩
      · split at h
        · simp at h
        · next hx _ =>
          simp only [Except.ok.injEq] at h
          exact Or.inr ⟨h.symm, hx⟩

theorem pieceOf_basic {p : Proper} {slot : Int} {y top heights : List Int} {r : Routing}
    {i : Nat} {pc : List Point} (h : pieceOf p slot y top heights r i = .ok pc) :
    pc.head? = some (pieceStart p y r i) ∧ pc.getLast? = some (pieceEnd p y r i) ∧
      pairsAll (fun P Q => P.x = Q.x ∨ P.y = Q.y) pc := by
  rcases pieceOf_cases h with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
  · exact ⟨rfl, rfl, Or.inr rfl, Or.inl hx, trivial⟩
  · exact ⟨rfl, rfl, Or.inr rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl, trivial⟩

theorem routePointsWith_spec {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {r : Routing} {routes : List EdgeRoute}
    (h : routePointsWith slot p layers x y top r = .ok routes) :
    layersOk p layers = true ∧ 1 ≤ slot ∧ x.length = p.nodes.length ∧
    ∀ rt ∈ routes, ∃ pcs, Zipped (fun i pc =>
        pieceOf p slot y top (layers.map (layerHeight p)) r i = .ok pc)
      (edgesOf p rt.original) pcs ∧ rt.points = dedup pcs.flatten := by
  unfold routePointsWith at h
  split at h
  · simp at h
  · next h1 =>
    split at h
    · simp at h
    · next h2 =>
      have hl : layersOk p layers = true := by
        refine Classical.byContradiction fun hc => ?_
        exact h2 (Or.inl (by simpa using hc))
      have hx : x.length = p.nodes.length := by
        refine Classical.byContradiction fun hc => ?_
        exact h2 (Or.inr (Or.inl hc))
      have hs : 1 ≤ slot := by
        refine Classical.byContradiction fun hc => ?_
        exact h2 (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
      refine ⟨hl, hs, hx, fun rt hrt => ?_⟩
      obtain ⟨o, _, hro⟩ := mapOk_mem _ _ routes h rt hrt
      unfold routeOf at hro
      split at hro
      · simp at hro
      · next pcs hpcs =>
        simp only [Except.ok.injEq] at hro
        subst hro
        exact ⟨pcs, mapOk_zipped _ _ _ hpcs, rfl⟩

theorem chain_junction_orthogonal {p : Proper} {layers : List (List Nat)}
    {x y : List Int} {r : Routing} (hr : route p layers x = .ok r) {i j : Nat}
    (hc : ChainLink p i j) :
    (pieceEnd p y r i).x = (pieceStart p y r j).x ∨
      (pieceEnd p y r i).y = (pieceStart p y r j).y := by
  obtain ⟨hi, hj, he, nd, hn, hd⟩ := hc
  obtain ⟨hl, _, _, _, hp, _⟩ := route_spec hr
  by_cases hh : 0 < nodeH p (edgeAt p j).tail
  · left
    have ht := portAt_eq (hp i hi).2
    have hs := portAt_eq (hp j hj).1
    simp only [pieceEnd, pieceStart]
    rw [ht, hs]
    have hlabel := route_dummy_label hr hn hd hh
    simp [he, portCoord, hn, hlabel]
  · right
    have hz := ((layersOk_spec hl).2.1 _ ((layersOk_spec hl).2.2.2.2 j hj).1).2
    have hzero : nodeH p (edgeAt p j).tail = 0 := by omega
    have hfk : frameKind p (edgeAt p j).tail = 0 := frameKind_of_chain ⟨nd, hn, hd⟩
    simp [pieceEnd, pieceStart, he, hzero, hfk]

theorem label_junction_misses_label {p : Proper} {layers : List (List Nat)}
    {x y : List Int} {r : Routing} (hr : route p layers x = .ok r) {i j : Nat}
    (hc : ChainLink p i j) (hh : 0 < nodeH p (edgeAt p j).tail) :
    Polyline.segMisses (pieceEnd p y r i) (pieceStart p y r j)
      (boxRect p x y (edgeAt p j).tail) := by
  obtain ⟨hi, hj, he, nd, hn, hd⟩ := hc
  obtain ⟨_, _, _, _, hp, _⟩ := route_spec hr
  have ht := portAt_eq (hp i hi).2
  have hs := portAt_eq (hp j hj).1
  apply Or.inl
  simp only [pieceEnd, pieceStart, boxRect]
  rw [ht, hs]
  have hlabel := route_dummy_label hr hn hd hh
  simp [he, portCoord, hn, hlabel]

theorem route_orthogonal_aux {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {r : Routing} {routes : List EdgeRoute} (hP : ProperShape p)
    (hr : route p layers x = .ok r)
    (h : routePointsWith slot p layers x y top r = .ok routes) :
    ∀ rt ∈ routes, Polyline.isOrthogonal rt.points = true := by
  intro rt hrt
  obtain ⟨_, _, _, hspec⟩ := routePointsWith_spec h
  obtain ⟨pcs, hz, hpts⟩ := hspec rt hrt
  rw [hpts, isOrthogonal_iff]
  apply pairsAll_dedup
  refine pairsAll_flatten_of _ (pieceStart p y r) (pieceEnd p y r) (ChainLink p) ?_
    (edgesOf p rt.original) pcs ?_ (hP rt.original)
  · exact fun _ _ hij => chain_junction_orthogonal hr hij
  · exact Zipped.imp _ _ (fun i _ pc hpc => pieceOf_basic hpc) hz

theorem mem_of_head' {l : List Nat} {a : Nat} (h : l.head? = some a) : a ∈ l := by
  obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp h
  simp

theorem flatten_head {S E : Nat → Point} :
    ∀ (es : List Nat) (pcs : List (List Point)),
      Zipped (fun i pc => pc.head? = some (S i) ∧ pc.getLast? = some (E i)) es pcs →
      ∀ i₀, es.head? = some i₀ → pcs.flatten.head? = some (S i₀)
  | [], _, _, i₀, h => by simp at h
  | i :: es', pcs, hz, i₀, h => by
    cases pcs with
    | nil => exact hz.elim
    | cons pc pcs' =>
      have hi : i = i₀ := by simpa using h
      rw [← hi]
      have h1 := hz.1.1
      simp only [List.flatten_cons]
      cases pc with
      | nil => simp at h1
      | cons q qs =>
        simp only [List.cons_append, List.head?_cons] at h1 ⊢
        exact h1

theorem flatten_last {S E : Nat → Point} :
    ∀ (es : List Nat) (pcs : List (List Point)),
      Zipped (fun i pc => pc.head? = some (S i) ∧ pc.getLast? = some (E i)) es pcs →
      ∀ i₁, es.getLast? = some i₁ → pcs.flatten.getLast? = some (E i₁)
  | [], _, _, i₁, h => by simp at h
  | [i], pcs, hz, i₁, h => by
    cases pcs with
    | nil => exact hz.elim
    | cons pc pcs' =>
      cases pcs' with
      | nil =>
        have hi : i = i₁ := by simpa using h
        rw [← hi]
        simpa using hz.1.2
      | cons _ _ => exact hz.2.elim
  | i :: j :: rest, pcs, hz, i₁, h => by
    cases pcs with
    | nil => exact hz.elim
    | cons pc pcs' =>
      cases pcs' with
      | nil => exact hz.2.elim
      | cons pc2 pcs'' =>
        have ih := flatten_last (j :: rest) (pc2 :: pcs'') hz.2 i₁ (by simpa using h)
        simp only [List.flatten_cons] at ih ⊢
        rw [List.getLast?_append, ih]
        rfl

theorem route_endpoints_aux {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {r : Routing} {routes : List EdgeRoute}
    (hr : route p layers x = .ok r) (h : routePointsWith slot p layers x y top r = .ok routes) :
    ∀ rt ∈ routes, ∀ i₀ i₁, (edgesOf p rt.original).head? = some i₀ →
      (edgesOf p rt.original).getLast? = some i₁ →
      ∃ px qx, sourcePort p x i₀ = .ok px ∧ targetPort p x i₁ = .ok qx ∧
        xAt x (edgeAt p i₀).tail - Int.fdiv (nodeW p (edgeAt p i₀).tail) 2 ≤ px ∧
        px ≤ xAt x (edgeAt p i₀).tail - Int.fdiv (nodeW p (edgeAt p i₀).tail) 2 +
          nodeW p (edgeAt p i₀).tail ∧
        xAt x (edgeAt p i₁).head - Int.fdiv (nodeW p (edgeAt p i₁).head) 2 ≤ qx ∧
        qx ≤ xAt x (edgeAt p i₁).head - Int.fdiv (nodeW p (edgeAt p i₁).head) 2 +
          nodeW p (edgeAt p i₁).head ∧
        rt.points.head? = some ⟨px, if frameKind p (edgeAt p i₀).tail = -2 then
          yAt y (edgeAt p i₀).tail else
          yAt y (edgeAt p i₀).tail + nodeH p (edgeAt p i₀).tail⟩ ∧
        rt.points.getLast? = some ⟨qx, yAt y (edgeAt p i₁).head⟩ := by
  intro rt hrt i₀ i₁ h0 h1
  obtain ⟨_, _, _, hspec⟩ := routePointsWith_spec h
  obtain ⟨pcs, hz, hpts⟩ := hspec rt hrt
  obtain ⟨_, _, _, _, hp, _⟩ := route_spec hr
  have hi0 := mem_edgesOf (mem_of_head' h0)
  have hi1 := mem_edgesOf (List.mem_of_getLast? h1)
  have pr0 := port_ranges hr hi0
  have pr1 := port_ranges hr hi1
  have hz' : Zipped (fun i pc => pc.head? = some (pieceStart p y r i) ∧
      pc.getLast? = some (pieceEnd p y r i)) (edgesOf p rt.original) pcs :=
    Zipped.imp _ _ (fun i _ pc hpc => ⟨(pieceOf_basic hpc).1, (pieceOf_basic hpc).2.1⟩) hz
  refine ⟨r.sourceX.getD i₀ 0, r.targetX.getD i₁ 0, (hp i₀ hi0).1, (hp i₁ hi1).2,
    pr0.1, pr0.2.1, pr1.2.2.1, pr1.2.2.2, ?_, ?_⟩
  · rw [hpts, dedup_head]
    exact flatten_head _ pcs hz' i₀ h0
  · rw [hpts, dedup_getLast]
    exact flatten_last _ pcs hz' i₁ h1

theorem chain_ne {p : Proper} {v : Nat} (hv : IsReal p v) :
    ∀ (es : List Nat), chainRel (ChainLink p) es →
      (∀ i₀, es.head? = some i₀ → (edgeAt p i₀).tail ≠ v) →
      (∀ i₁, es.getLast? = some i₁ → (edgeAt p i₁).head ≠ v) →
      ∀ i ∈ es, (edgeAt p i).tail ≠ v ∧ (edgeAt p i).head ≠ v
  | [], _, _, _, i, hi => by simp at hi
  | [i'], _, h0, h1, i, hi => by
    have hii : i = i' := by simpa using hi
    rw [hii]
    exact ⟨h0 i' rfl, h1 i' rfl⟩
  | i' :: j :: rest, hc, h0, h1, i, hi => by
    obtain ⟨_, _, hhead, nd, hnd, hdum⟩ := hc.1
    have hj : (edgeAt p j).tail ≠ v := by
      intro hjv
      have := hv nd (by rw [← hjv]; exact hnd)
      rw [this] at hdum
      exact absurd hdum (by decide)
    have ih := chain_ne hv (j :: rest) hc.2
      (fun i₀ h => by
        have e := Option.some.inj h
        rw [← e]
        exact hj)
      (fun i₁ h => h1 i₁ (by simpa using h))
    rcases List.mem_cons.mp hi with hii | hi'
    · rw [hii]
      exact ⟨h0 i' rfl, by rw [hhead]; exact hj⟩
    · exact ih i hi'

theorem run_cases {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r) {i : Nat} (hi : i < p.edges.length) :
    (frameKind p (edgeAt p i).tail ≠ -2 ∧ runOf r i = r.sourceX.getD i 0) ∨
    (frameKind p (edgeAt p i).tail = -2 ∧
      runOf r i = xAt x (edgeAt p i).tail - Int.fdiv (nodeW p (edgeAt p i).tail) 2) := by
  obtain ⟨_, hrun⟩ := route_run_spec hr
  unfold runOf
  rw [hrun i hi]
  unfold runCoord leftOf
  by_cases h : frameKind p (edgeAt p i).tail = -2
  · exact Or.inr ⟨h, by simp [h]⟩
  · exact Or.inl ⟨h, by simp [h]⟩

theorem run_ranges {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r) {i : Nat} (hi : i < p.edges.length) :
    xAt x (edgeAt p i).tail - Int.fdiv (nodeW p (edgeAt p i).tail) 2 ≤ runOf r i ∧
      runOf r i ≤ xAt x (edgeAt p i).tail - Int.fdiv (nodeW p (edgeAt p i).tail) 2 +
        nodeW p (edgeAt p i).tail := by
  obtain ⟨hl, _, _, _, _, _, _⟩ := route_spec hr
  obtain ⟨_, hsz, _, _, hedge⟩ := layersOk_spec hl
  have hw := (hsz _ (hedge i hi).1).1
  have pr := port_ranges hr hi
  rcases run_cases hr hi with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h]
    exact ⟨pr.1, pr.2.1⟩
  · rw [h]
    omega

theorem mid_bounds {slot gap : Int} {rankGap : Nat → Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {r : Routing} (hr : route p layers x = .ok r)
    (hF : CoordFacts p layers x y top r gap rankGap slot) {i : Nat}
    (hi : i < p.edges.length) (hne : runOf r i ≠ r.targetX.getD i 0) :
    top.getD (gapOf p i) 0 + (layers.map (layerHeight p)).getD (gapOf p i) 0 ≤
      midOf p slot top (layers.map (layerHeight p)) r i ∧
    midOf p slot top (layers.map (layerHeight p)) r i ≤ top.getD (gapOf p i + 1) 0 := by
  obtain ⟨hg, _, _, _, hslot⟩ := route_segment_facts hr hi
  obtain ⟨hs0, hs1⟩ := hslot hne
  obtain ⟨l, hl⟩ : ∃ l, layers[gapOf p i]? = some l :=
    ⟨layers[gapOf p i]'(by omega), List.getElem?_eq_getElem _⟩
  have hb := hF.band_step (gapOf p i) l hl hg
  have hsl := hF.slot_pos
  have hrg := hF.half_slot_le (gapOf p i)
  have hf : 0 ≤ Int.fdiv slot 2 := Int.fdiv_nonneg (by omega) (by decide)
  unfold midOf
  rw [heights_getD hl]
  generalize ((r.gaps.getD (gapOf p i) default).segments.getD (r.segment.getD i 0) default).slot
    = s at hs0 hs1 ⊢
  generalize (r.gaps.getD (gapOf p i) default).slots = S at hs1 hb
  have m1 : 0 ≤ slot * (s + 1) := Int.mul_nonneg (by omega) (by omega)
  have m2 : slot * (s + 1) ≤ slot * S := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

theorem piece_pairs {slot gap : Int} {rankGap : Nat → Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {r : Routing} (hr : route p layers x = .ok r)
    (hF : CoordFacts p layers x y top r gap rankGap slot) {v : Nat} (hv : v < p.nodes.length)
    (hvpos : 0 < nodeH p v)
    {i : Nat} (hi : i < p.edges.length) (hvt : (edgeAt p i).tail ≠ v)
    (hvh : (edgeAt p i).head ≠ v) {pc : List Point}
    (hpc : pieceOf p slot y top (layers.map (layerHeight p)) r i = .ok pc) :
    pairsAll (fun P Q => Polyline.segMisses P Q (boxRect p x y v)) pc := by
  have hG := geo_ok hr hF
  obtain ⟨hl, _, _, _, hp, _⟩ := route_spec hr
  obtain ⟨_, _, _, hcov, hedge⟩ := layersOk_spec hl
  obtain ⟨ht, hh, hrk⟩ := hedge i hi
  obtain ⟨_, _, _, h0⟩ := hcov _ ht
  have pr := port_ranges hr hi
  have hrk' : (routeGeo p layers x y top).rk (edgeAt p i).head =
      (routeGeo p layers x y top).rk (edgeAt p i).tail + 1 := by
    show (Elegant.Layered.rk p.rank (edgeAt p i).head).toNat =
      (Elegant.Layered.rk p.rank (edgeAt p i).tail).toNat + 1
    omega
  have hc := pieceOf_cases hpc
  have key := piece_miss (G := routeGeo p layers x y top) hG ht hh hv hrk' (Ne.symm hvt)
    (Ne.symm hvh) hvpos (sx := r.sourceX.getD i 0) (run := runOf r i)
    (tx := r.targetX.getD i 0) ⟨pr.1, pr.2.1⟩
    ((run_cases hr hi).imp (fun h => ⟨h.1, run_ranges hr hi⟩) id)
    ⟨pr.2.2.1, pr.2.2.2⟩ (pc := pc) (by
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨?_, h2⟩
        exact h1
      · refine Or.inr ⟨midOf p slot top (layers.map (layerHeight p)) r i,
          (mid_bounds hr hF hi h2).1, (mid_bounds hr hF hi h2).2, ?_⟩
        exact h1)
  exact key

theorem route_avoids_aux {slot gap : Int} {rankGap : Nat → Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {r : Routing} {routes : List EdgeRoute} (hP : ProperShape p)
    (hr : route p layers x = .ok r) (h : routePointsWith slot p layers x y top r = .ok routes)
    (hF : CoordFacts p layers x y top r gap rankGap slot) :
    ∀ rt ∈ routes, ∀ i₀ i₁, (edgesOf p rt.original).head? = some i₀ →
      (edgesOf p rt.original).getLast? = some i₁ →
      ∀ v, v < p.nodes.length → IsReal p v → v ≠ (edgeAt p i₀).tail → v ≠ (edgeAt p i₁).head →
        ¬ Polyline.hitsRect rt.points (boxRect p x y v) := by
  intro rt hrt i₀ i₁ h0 h1 v hv hreal hv0 hv1
  refine Classical.byCases (fun hvpos : 0 < nodeH p v => ?_) (fun hvpos hh => hvpos hh.2.1)
  obtain ⟨_, _, _, hspec⟩ := routePointsWith_spec h
  obtain ⟨pcs, hz, hpts⟩ := hspec rt hrt
  obtain ⟨hl, _, _, _, hp, _⟩ := route_spec hr
  obtain ⟨_, hsz, _, hcov, hedge⟩ := layersOk_spec hl
  have hG := geo_ok hr hF
  have hne := chain_ne hreal (edgesOf p rt.original) (hP _)
    (fun i' hi' => by
      rw [h0] at hi'
      have e := Option.some.inj hi'
      rw [← e]
      exact Ne.symm hv0)
    (fun i' hi' => by
      rw [h1] at hi'
      have e := Option.some.inj hi'
      rw [← e]
      exact Ne.symm hv1)
  rw [hpts]
  apply Polyline.not_hits_of_allMiss
  rw [allSegsMiss_iff]
  apply pairsAll_dedup
  refine pairsAll_flatten_of (fun P Q => Polyline.segMisses P Q (boxRect p x y v))
    (pieceStart p y r) (pieceEnd p y r) (ChainLink p) ?_ (edgesOf p rt.original) pcs ?_
    (hP rt.original)
  · intro i j hij
    obtain ⟨hi, hj, hhead, nd, hnd, hdum⟩ := hij
    have hd : (edgeAt p j).tail < p.nodes.length := (hedge j hj).1
    have hvd : v ≠ (edgeAt p j).tail := by
      intro hvd
      have := hreal nd (by rw [hvd]; exact hnd)
      rw [this] at hdum
      exact absurd hdum (by decide)
    have pi := port_ranges hr hi
    have pj := port_ranges hr hj
    rw [hhead] at pi
    have hnt : (routeGeo p layers x y top).bd (edgeAt p j).tail ≠ -2 := by
      show frameKind p (edgeAt p j).tail ≠ -2
      rw [frameKind_of_chain ⟨nd, hnd, hdum⟩]
      decide
    have hfk : frameKind p (edgeAt p j).tail = 0 := frameKind_of_chain ⟨nd, hnd, hdum⟩
    have key := junction_miss (G := routeGeo p layers x y top) hG hd hv hvd hnt hvpos
      (tx := r.targetX.getD i 0) (sx := r.sourceX.getD j 0) ⟨pi.2.2.1, pi.2.2.2⟩
      ⟨pj.1, pj.2.1⟩
    have hps : pieceStart p y r j =
        ⟨r.sourceX.getD j 0, (routeGeo p layers x y top).yv (edgeAt p j).tail +
          (routeGeo p layers x y top).hv (edgeAt p j).tail⟩ := by
      simp [pieceStart, routeGeo, hfk]
    have hpe : pieceEnd p y r i =
        ⟨r.targetX.getD i 0, (routeGeo p layers x y top).yv (edgeAt p j).tail⟩ := by
      simp only [pieceEnd, routeGeo, hhead]
    rw [hps, hpe, boxRect]
    exact key
  · exact Zipped.imp _ _ (fun i hi pc hpc =>
      ⟨(pieceOf_basic hpc).1, (pieceOf_basic hpc).2.1,
        piece_pairs hr hF hv hvpos (mem_edgesOf hi) (hne i hi).1 (hne i hi).2 hpc⟩) hz

theorem slots_separate_aux {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r) :
    ∀ g ∈ r.gaps, ∀ s ∈ g.segments, ∀ t ∈ g.segments,
      (s.tail ≠ t.tail ∨ s.head ≠ t.head) → segConflict s t = true → s.slot ≠ t.slot := by
  obtain ⟨_, _, _, _, _, hgaps, _⟩ := route_spec hr
  intro g hg s hs t ht htr hc
  rw [hgaps] at hg
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg
  obtain ⟨i, hi, rfl⟩ := mem_numberGap_segments hs
  obtain ⟨j, hj, rfl⟩ := mem_numberGap_segments ht
  have hij : i ≠ j := by
    rintro rfl
    simp at htr
  exact numberGap_separates _ hi hj hij hc

theorem edgeAt_append_left {es new : List ProperEdge} {i : Nat} (hi : i < es.length) :
    (es ++ new).getD i default = es.getD i default := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem edgeAt_append_right {es new : List ProperEdge} {k : Nat} :
    (es ++ new).getD (es.length + k) default = new.getD k default := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]

theorem edgesOfL_append (es new : List ProperEdge) (o : Nat) :
    (List.range (es ++ new).length).filter (fun i => ((es ++ new).getD i default).original == o) =
      (List.range es.length).filter (fun i => (es.getD i default).original == o) ++
      ((List.range new.length).filter (fun k => (new.getD k default).original == o)).map
        (fun k => es.length + k) := by
  rw [List.length_append, List.range_add, List.filter_append, List.filter_map]
  congr 1
  · apply List.filter_congr
    intro i hi
    rw [edgeAt_append_left (List.mem_range.mp hi)]
  · congr 1
    apply List.filter_congr
    intro k _
    simp only [Function.comp, edgeAt_append_right]

theorem chainRel_mono {R R' : Nat → Nat → Prop} (hR : ∀ i j, R i j → R' i j) :
    ∀ l : List Nat, chainRel R l → chainRel R' l
  | [], _ => trivial
  | [_], _ => trivial
  | i :: j :: rest, h => ⟨hR i j h.1, chainRel_mono hR (j :: rest) h.2⟩

theorem properShape_of_metadata {p p' : Proper} (he : p'.edges = p.edges)
    (hd : ∀ v : Nat, (p'.nodes[v]?).map (·.dummy) = (p.nodes[v]?).map (·.dummy))
    (h : ProperShape p) : ProperShape p' := by
  intro o
  have ho : edgesOf p' o = edgesOf p o := by simp [edgesOf, edgeAt, he]
  rw [ho]
  apply chainRel_mono (l := edgesOf p o) _ (h o)
  intro i j hij
  obtain ⟨hi, hj, hh, nd, hn, hnd⟩ := hij
  have ht : (p'.nodes[(edgeAt p j).tail]?).map (·.dummy) = some true := by
    rw [hd, hn]
    simp [hnd]
  cases hp : p'.nodes[(edgeAt p j).tail]? with
  | none => simp [hp] at ht
  | some nd' =>
    have hd' : nd'.dummy = true := by simpa [hp] using ht
    exact ⟨by simpa [he] using hi, by simpa [he] using hj,
      by simpa [edgeAt, he] using hh, nd', by simpa [edgeAt, he] using hp, hd'⟩

theorem chainRel_map_range (R : Nat → Nat → Prop) :
    ∀ (s : Nat) (f : Nat → Nat), (∀ k, k + 1 < s → R (f k) (f (k + 1))) →
      chainRel R ((List.range s).map f)
  | 0, _, _ => trivial
  | s + 1, f, h => by
    cases s with
    | zero => simp [chainRel]
    | succ s' =>
      have ih := chainRel_map_range R (s' + 1) (f ∘ Nat.succ) (fun k hk => h (k + 1) (by omega))
      rw [List.range_succ_eq_map (n := s'), List.map_cons] at ih
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.range_succ_eq_map (n := s'),
        List.map_cons]
      exact ⟨h 0 (by omega), ih⟩

def NInv (q : Proper) (k : Nat) : Prop :=
  (∀ i, i < q.edges.length → (edgeAt q i).original < k) ∧
    ∀ o, chainRel (ChainLink q) (edgesOf q o)

theorem chainLink_append {q q' : Proper} {new : List ProperEdge} {extra : List ProperNode}
    (hE : q'.edges = q.edges ++ new) (hN : q'.nodes = q.nodes ++ extra) {i j : Nat}
    (h : ChainLink q i j) : ChainLink q' i j := by
  obtain ⟨hi, hj, hhead, nd, hnd, hd⟩ := h
  have hi' : i < q'.edges.length := by rw [hE]; simp; omega
  have hj' : j < q'.edges.length := by rw [hE]; simp; omega
  have ei : edgeAt q' i = edgeAt q i := by
    simp only [edgeAt, hE]
    exact edgeAt_append_left hi
  have ej : edgeAt q' j = edgeAt q j := by
    simp only [edgeAt, hE]
    exact edgeAt_append_left hj
  have hv : (edgeAt q j).tail < q.nodes.length := by
    have := (List.getElem?_eq_some_iff.mp hnd).1
    exact this
  refine ⟨hi', hj', by rw [ei, ej]; exact hhead, nd, ?_, hd⟩
  rw [ej, hN, List.getElem?_append_left hv]
  exact hnd

open NormalizeImpl in
theorem normalizeEdge_nInv {slot : Int} {q q' : Proper} {e : Edge} {idx : Nat}
    (h : NormalizeImpl.normalizeEdge slot q e idx = .ok q') (hI : NInv q idx) :
    NInv q' (idx + 1) := by
  unfold NormalizeImpl.normalizeEdge at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    exact ⟨fun i hi => Nat.lt_succ_of_lt (hI.1 i hi), hI.2⟩
  · split at h
    · simp at h
    · split at h
      · simp at h
      · simp only [Except.ok.injEq] at h
        subst h
        generalize (rk q.rank e.head - rk q.rank e.tail).toNat = s
        have hE : (appendChain slot q e idx s).edges =
            q.edges ++ NormalizeImpl.chainEdges e idx q.nodes.length s := rfl
        have hN : (appendChain slot q e idx s).nodes =
            q.nodes ++ NormalizeImpl.dummyNodes e idx slot s := rfl
        have hlen : (NormalizeImpl.chainEdges e idx q.nodes.length s).length = s := by
          simp [NormalizeImpl.chainEdges]
        have hget : ∀ k, k < s → (NormalizeImpl.chainEdges e idx q.nodes.length s).getD k default =
            { tail := NormalizeImpl.chainNode e.tail e.head q.nodes.length s k,
              head := NormalizeImpl.chainNode e.tail e.head q.nodes.length s (k + 1),
              decl := e.decl, original := idx } := by
          intro k hk
          simp [NormalizeImpl.chainEdges, List.getD_eq_getElem?_getD, hk]
        have hnode : ∀ k, k + 1 < s →
            (appendChain slot q e idx s).nodes[q.nodes.length + k]? =
              some ⟨{ decl := e.decl, w := slot, h := 0 }, true, some idx, false⟩ := by
          intro k hk
          rw [hN, List.getElem?_append_right (Nat.le_add_right _ _)]
          simp [NormalizeImpl.dummyNodes, List.getElem?_replicate]
          omega
        refine ⟨?_, ?_⟩
        · intro i hi
          rw [hE] at hi
          simp only [edgeAt, hE]
          by_cases hm : i < q.edges.length
          · rw [edgeAt_append_left hm]
            exact Nat.lt_succ_of_lt (hI.1 i hm)
          · obtain ⟨k, rfl⟩ : ∃ k, i = q.edges.length + k := ⟨i - q.edges.length, by omega⟩
            rw [edgeAt_append_right]
            simp only [List.length_append, hlen] at hi
            rw [hget k (by omega)]
            exact Nat.lt_succ_self idx
        · intro o
          have hEo : edgesOf (appendChain slot q e idx s) o =
              edgesOf q o ++ ((List.range s).filter (fun _ => idx == o)).map
                (fun k => q.edges.length + k) := by
            unfold edgesOf
            simp only [edgeAt, hE]
            rw [edgesOfL_append, hlen]
            congr 2
            apply List.filter_congr
            intro k hk
            rw [hget k (List.mem_range.mp hk)]
          rw [hEo]
          by_cases ho : o = idx
          · subst ho
            have hold : edgesOf q o = [] := by
              apply List.filter_eq_nil_iff.mpr
              intro i hi
              have := hI.1 i (List.mem_range.mp hi)
              simp only [beq_iff_eq]
              omega
            rw [hold]
            have hall : (List.range s).filter (fun _ => o == o) = List.range s := by
              apply List.filter_eq_self.mpr
              intro k _
              simp
            rw [hall, List.nil_append]
            apply chainRel_map_range
            intro k hk
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [hE]; simp; omega
            · rw [hE]; simp; omega
            · simp only [edgeAt, hE]
              rw [edgeAt_append_right, edgeAt_append_right, hget k (by omega), hget (k + 1) hk]
            · simp only [edgeAt, hE]
              rw [edgeAt_append_right, hget (k + 1) hk]
              have hne1 : k + 1 ≠ 0 := by omega
              have hne2 : k + 1 ≠ s := by omega
              refine ⟨⟨{ decl := e.decl, w := slot, h := 0 }, true, some o, false⟩, ?_, rfl⟩
              simp only [NormalizeImpl.chainNode, hne1, hne2, ↓reduceIte]
              have := hnode k hk
              rw [Nat.add_sub_cancel]
              exact this
          · have hnil : (List.range s).filter (fun _ => idx == o) = [] := by
              apply List.filter_eq_nil_iff.mpr
              intro k _
              simp only [beq_iff_eq]
              omega
            rw [hnil, List.map_nil, List.append_nil]
            exact chainRel_mono (fun i j hij => chainLink_append hE hN hij) _ (hI.2 o)

open NormalizeImpl in
theorem normalizeLoop_nInv {slot : Int} :
    ∀ (l : List Edge) (k : Nat) (q q' : Proper),
      NormalizeImpl.normalizeLoop slot (l.zipIdx k) q = .ok q' → NInv q k →
      NInv q' (k + l.length)
  | [], k, q, q', h, hI => by
    simp only [List.zipIdx_nil, NormalizeImpl.normalizeLoop, Except.ok.injEq] at h
    subst h
    simpa using hI
  | e :: l, k, q, q', h, hI => by
    rw [List.zipIdx_cons] at h
    unfold NormalizeImpl.normalizeLoop at h
    split at h
    · simp at h
    · next q1 h1 =>
      have hI1 := normalizeEdge_nInv h1 hI
      have := normalizeLoop_nInv l (k + 1) q1 q' h hI1
      have e1 : k + (e :: l).length = k + 1 + l.length := by
        simp only [List.length_cons]
        omega
      rw [e1]
      exact this

theorem normalize_shape {g : Graph} {rank : List Int} {p : Proper}
    (h : NormalizeImpl.normalize g rank = .ok p) : ProperShape p := by
  unfold NormalizeImpl.normalize at h
  split at h
  · simp at h
  · next slot hs =>
    split at h
    · have hbase : NInv { nodes := g.nodes.map fun n => ⟨n, false, none, false⟩
                          edges := []
                          rank := rank
                          chains := [] } 0 :=
        ⟨fun i hi => by simp at hi, fun o => by simp [edgesOf, chainRel]⟩
      exact (normalizeLoop_nInv g.edges 0 _ p h hbase).2
    · simp at h

def GapDeclsDistinct (p : Proper) : Prop :=
  ∀ i j, i < p.edges.length → j < p.edges.length → gapOf p i = gapOf p j →
    (edgeAt p i).decl = (edgeAt p j).decl → i = j

theorem routePoints_eq {p : Proper} {layers : List (List Nat)} {x y top : List Int}
    {r : Routing} {routes : List EdgeRoute} (h : routePoints p layers x y top r = .ok routes) :
    ∃ slot, NormalizeImpl.defaultSlot = some slot ∧
      routePointsWith slot p layers x y top r = .ok routes := by
  unfold routePoints at h
  split at h
  · next slot hs => exact ⟨slot, hs, h⟩
  · simp at h

structure ReversedLane where
  original : Nat
  lane : Int
  sourceGap : Nat
  targetGap : Nat
  sourceSegment : Nat
  targetSegment : Nat
  sourceX : Int
  targetX : Int
  targetRun : Int
  sourceNode : Nat
  targetNode : Nat
deriving Repr, Inhabited

structure LaneRouting where
  routing : Routing
  runs : List ReversedLane
deriving Repr, Inhabited

def reversedEdge (reversed : List Bool) (p : Proper) (i : Nat) : Bool :=
  reversed.getD (edgeAt p i).original false

def laneRight (p : Proper) (x : List Int) : Int :=
  (List.range p.nodes.length).foldl (fun right v =>
    max right (xAt x v - Int.fdiv (nodeW p v) 2 + nodeW p v +
      (p.nodes.getD v default).node.loopExtent)) 0

def reverseRunMid (slot : Int) (top heights : List Int) (r : Routing)
    (gap segment : Nat) : Int :=
  top.getD gap 0 + heights.getD gap 0 +
    slot * (((r.gaps.getD gap default).segments.getD segment default).slot + 1) +
      Int.fdiv slot 2

def laneCrossings (slot : Int) (top heights : List Int) (r : Routing) (runs : List ReversedLane)
    (left right : Int) : List Int :=
  runs.flatMap fun run =>
    [(run.sourceX, reverseRunMid slot top heights r run.sourceGap run.sourceSegment),
      (run.targetX, reverseRunMid slot top heights r run.targetGap run.targetSegment)].filterMap
      fun h => if min h.1 run.lane < right ∧ left ≤ max h.1 run.lane then some h.2 else none


end RouteImpl
end Layered
end Elegant
