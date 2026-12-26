import ElegantGeometry.Route
import Elegant.Layered.Cycles
import Elegant.Layered.Rank
import Elegant.Layered.Normalize
import Elegant.Layered.Order

set_option autoImplicit false

namespace Elegant
namespace Layered

structure RoutingSegment where
  tail : Nat
  head : Nat
  decl : Nat
  slot : Int
  sourceX : Int
  targetX : Int
  edges : List Nat
  run : Nat := 0
deriving DecidableEq, Repr, Inhabited

structure RoutingGap where
  segments : List RoutingSegment
  slots : Int
deriving DecidableEq, Repr, Inhabited

structure Routing where
  gaps : List RoutingGap
  sourceX : List Int
  targetX : List Int
  sourceRun : List Int
  segment : List Nat
deriving DecidableEq, Repr, Inhabited

structure EdgeRoute where
  original : Nat
  points : List Point
deriving DecidableEq, Repr, Inhabited

namespace RouteImpl

def edgeAt (p : Proper) (i : Nat) : ProperEdge := p.edges.getD i default

def nodeW (p : Proper) (v : Nat) : Int :=
  match p.nodes[v]? with
  | some n => n.node.w
  | none => 0

def nodeH (p : Proper) (v : Nat) : Int :=
  match p.nodes[v]? with
  | some n => n.node.h
  | none => 0

def nodeDecl (p : Proper) (v : Nat) : Nat :=
  match p.nodes[v]? with
  | some n => n.node.decl
  | none => 0

def xAt (x : List Int) (v : Nat) : Int := x.getD v 0

def frameKind (p : Proper) (v : Nat) : Int :=
  match p.nodes[v]? with
  | some n => if n.dummy then 0 else n.node.border
  | none => 0

def IsTop (p : Proper) (v : Nat) : Prop := frameKind p v = -2

def IsBottom (p : Proper) (v : Nat) : Prop := frameKind p v = 2

def IsFrame (p : Proper) (v : Nat) : Prop := IsTop p v ∨ IsBottom p v

def leftOf (p : Proper) (x : List Int) (v : Nat) : Int := xAt x v - Int.fdiv (nodeW p v) 2

def layerHeight (p : Proper) (layer : List Nat) : Int :=
  layer.foldl (fun m v => max m (nodeH p v)) 0

def mapOk {α β : Type} (f : α → Except LayoutError β) : List α → Except LayoutError (List β)
  | [] => .ok []
  | a :: as =>
    match f a with
    | .error e => .error e
    | .ok b =>
      match mapOk f as with
      | .error e => .error e
      | .ok bs => .ok (b :: bs)

def sizesOk (p : Proper) : Bool :=
  p.nodes.all fun n =>
    decide (0 ≤ n.node.w ∧ n.node.w ≤ I32_MAX ∧ 0 ≤ n.node.h ∧ n.node.h ≤ I32_MAX)

def layersOk (p : Proper) (layers : List (List Nat)) : Bool :=
  decide (p.rank.length = p.nodes.length) && sizesOk p &&
    (List.range layers.length).all (fun k =>
      (layers.getD k []).all fun v => decide (v < p.nodes.length ∧ rk p.rank v = (k : Int))) &&
    decide layers.flatten.Nodup &&
    (List.range p.nodes.length).all (fun v => layers.flatten.contains v) &&
    p.edges.all fun e =>
      decide (e.tail < p.nodes.length ∧ e.head < p.nodes.length ∧
        rk p.rank e.head = rk p.rank e.tail + 1)

def otherEnd (e : ProperEdge) (v : Nat) : Nat := if e.tail = v then e.head else e.tail

def neighbourLE (p : Proper) (x : List Int) (a b : Nat) : Bool :=
  decide (xAt x a < xAt x b ∨ (xAt x a = xAt x b ∧
    (nodeDecl p a < nodeDecl p b ∨ (nodeDecl p a = nodeDecl p b ∧ a ≤ b))))

def portNeighbours (p : Proper) (x : List Int) (v : Nat) (es : List Nat) : List Nat :=
  ((es.map fun i => otherEnd (edgeAt p i) v).eraseDups).mergeSort (neighbourLE p x)

def outgoingOf (p : Proper) (v : Nat) : List Nat :=
  (List.range p.edges.length).filter fun i => (edgeAt p i).tail == v

def incomingOf (p : Proper) (v : Nat) : List Nat :=
  (List.range p.edges.length).filter fun i => (edgeAt p i).head == v

def soleLabelPort? (p : Proper) (x : List Int) (v : Nat) (ns : List Nat)
    (left w : Int) : Option Int :=
  match ns with
  | [u] =>
    if (p.nodes[u]?.map (·.label)).getD false = true ∧
        (p.nodes[v]?.map (·.dummy)).getD true = false ∧ frameKind p v = 0 ∧
        (p.nodes[v]?.map (·.node.centerPort)).getD false = false ∧
        0 < nodeH p v then
      let anchor := leftOf p x u
      let inset := max 1 (Int.fdiv w 8)
      if left + inset ≤ anchor ∧ anchor ≤ left + w - inset then some anchor else none
    else none
  | _ => none

def fanSep (p : Proper) (v : Nat) : Int :=
  (p.nodes[v]?.map (·.node.fanGap)).getD 0

def fanEligible (p : Proper) (v : Nat) (ns : List Nat) : Bool :=
  decide (2 ≤ ns.length) && decide (0 < fanSep p v) &&
    ((p.nodes[v]?.map (·.dummy)).getD true == false) && (frameKind p v == 0) &&
    ((p.nodes[v]?.map (·.node.centerPort)).getD false == false) &&
    decide (0 < nodeH p v)

def soleFacing (p : Proper) (v u : Nat) (es : List Nat) : Bool :=
  match es.find? (fun i => otherEnd (edgeAt p i) v == u) with
  | none => false
  | some i =>
    if (edgeAt p i).tail == v then
      (incomingOf p u).all (fun j => otherEnd (edgeAt p j) u == v)
    else
      (outgoingOf p u).all (fun j => otherEnd (edgeAt p j) u == v)

def faceCandidate? (p : Proper) (x : List Int) (v u : Nat) (es : List Nat) : Option Int :=
  if (p.nodes[u]?.map (·.label)).getD false then
    if 0 < (p.nodes[u]?.map (·.node.railBias)).getD 0 then some (leftOf p x u) else none
  else if u ≠ v ∧ (p.nodes[u]?.map (·.node.border)).getD 0 = 0 ∧
      (p.nodes[u]?.map (·.node.centerPort)).getD false = false ∧
      soleFacing p v u es = true then
    some (xAt x u)
  else none

def fanStep (left w sep : Int) (k j : Nat) (prev : Int) (cand : Option Int) : Int :=
  match cand with
  | some c =>
    if left + max 1 (Int.fdiv w 8) ≤ c ∧ c ≤ left + w - max 1 (Int.fdiv w 8) ∧
        (j = 0 ∨ sep ≤ c - prev) ∧
        (k ≤ j + 1 ∨ sep ≤
          left + Int.fdiv (((j : Int) + 2) * w) ((k : Int) + 1) - c) then
      c
    else
      left + Int.fdiv (((j : Int) + 1) * w) ((k : Int) + 1)
  | none => left + Int.fdiv (((j : Int) + 1) * w) ((k : Int) + 1)

def fanPortFor (p : Proper) (x : List Int) (v : Nat) (es : List Nat)
    (left w sep : Int) (k u : Nat) : List Nat → Nat → Int → Int
  | [], j, _ => left + Int.fdiv (((j : Int) + 1) * w) ((k : Int) + 1)
  | a :: as, j, prev =>
    if a = u then fanStep left w sep k j prev (faceCandidate? p x v a es)
    else fanPortFor p x v es left w sep k u as (j + 1)
      (fanStep left w sep k j prev (faceCandidate? p x v a es))

private def peer? (p : Proper) (v u : Nat) (es : List Nat) : Option Nat := do
  let i ← es.find? (fun i => otherEnd (edgeAt p i) v == u)
  let chain ← p.chains[(edgeAt p i).original]?
  let a ← chain.head?
  if a == v then chain.getLast? else some a

private def equalPeers (p : Proper) (x : List Int) (v : Nat) (es : List Nat) (a b : Nat) : Bool :=
  if !(p.nodes[a]?.map (·.label)).getD false || !(p.nodes[b]?.map (·.label)).getD false then false
  else
    match peer? p v a es, peer? p v b es with
    | some l, some r =>
      decide (l ≠ r ∧ rk p.rank l = rk p.rank r ∧
        nodeW p l = nodeW p r ∧ nodeH p l = nodeH p r ∧
        (xAt x l + xAt x r - 2 * xAt x v).natAbs ≤ 1)
    | _, _ => false

def pairedRails (p : Proper) (x : List Int) (v : Nat) (es ns : List Nat) : Bool :=
  match ns with
  | [a, b] =>
    if !equalPeers p x v es a b then true
    else
      match faceCandidate? p x v a es, faceCandidate? p x v b es with
      | some first, some last =>
        let w := nodeW p v
        let left := leftOf p x v
        let inset := max 1 (Int.fdiv w 8)
        let gap := fanSep p v
        decide (left + inset ≤ first ∧ first ≤ left + w - inset ∧
          gap ≤ left + Int.fdiv (2 * w) 3 - first ∧
          left + inset ≤ last ∧ last ≤ left + w - inset ∧ gap ≤ last - first)
      | _, _ => false
  | _ => true

def portCoord (p : Proper) (x : List Int) (v : Nat) (es : List Nat) (i : Nat) : Int :=
  let w := nodeW p v
  let left := xAt x v - Int.fdiv w 2
  if (p.nodes[v]?.map (·.label)).getD false then left
  else
    let ns := portNeighbours p x v es
    match soleLabelPort? p x v ns left w with
    | some anchor => anchor
    | none =>
      if fanEligible p v ns && pairedRails p x v es ns then
        fanPortFor p x v es left w (fanSep p v) ns.length (otherEnd (edgeAt p i) v) ns 0 left
      else
        let j := ns.idxOf (otherEnd (edgeAt p i) v)
        left + Int.fdiv (((j : Int) + 1) * w) ((ns.length : Int) + 1)

def portAt (p : Proper) (x : List Int) (v : Nat) (es : List Nat) (i : Nat) :
    Except LayoutError Int :=
  if portCoord p x v es i < I32_MIN ∨ I32_MAX < portCoord p x v es i then .error .overflow
  else .ok (portCoord p x v es i)

def sourcePort (p : Proper) (x : List Int) (i : Nat) : Except LayoutError Int :=
  portAt p x (edgeAt p i).tail (outgoingOf p (edgeAt p i).tail) i

def targetPort (p : Proper) (x : List Int) (i : Nat) : Except LayoutError Int :=
  portAt p x (edgeAt p i).head (incomingOf p (edgeAt p i).head) i

def runCoord (p : Proper) (x sx : List Int) (i : Nat) : Int :=
  if frameKind p (edgeAt p i).tail = -2 then leftOf p x (edgeAt p i).tail else sx.getD i 0

def runAt (p : Proper) (x sx : List Int) (i : Nat) : Except LayoutError Int :=
  if runCoord p x sx i < I32_MIN ∨ I32_MAX < runCoord p x sx i then .error .overflow
  else .ok (runCoord p x sx i)

def gapOf (p : Proper) (i : Nat) : Nat := (rk p.rank (edgeAt p i).tail).toNat

def gapEdges (p : Proper) (g : Nat) : List Nat :=
  (List.range p.edges.length).filter fun i => gapOf p i == g

def segKey (p : Proper) (i : Nat) : Nat × Nat := ((edgeAt p i).tail, (edgeAt p i).head)

def gapKeys (p : Proper) (g : Nat) : List (Nat × Nat) :=
  ((gapEdges p g).map (segKey p)).eraseDups

def minDecl : List Nat → Nat
  | [] => 0
  | d :: ds => ds.foldl min d

def buildSegment (p : Proper) (sx tx : List Int) (g : Nat) (k : Nat × Nat) : RoutingSegment :=
  let es := (gapEdges p g).filter fun i => segKey p i == k
  { tail := k.1, head := k.2, decl := minDecl (es.map fun i => (edgeAt p i).decl), slot := -1,
    sourceX := sx.getD (es.headD 0) 0, targetX := tx.getD (es.headD 0) 0, edges := es }

def gapSegments (p : Proper) (sx tx : List Int) (g : Nat) : List RoutingSegment :=
  (gapKeys p g).map (buildSegment p sx tx g)

def segStraight (a : RoutingSegment) : Bool := decide (a.sourceX = a.targetX)

def segConflict (a b : RoutingSegment) : Bool :=
  !segStraight a && !segStraight b &&
    decide (max (min a.sourceX a.targetX) (min b.sourceX b.targetX) ≤
      min (max a.sourceX a.targetX) (max b.sourceX b.targetX))

def segClass (a : RoutingSegment) : Nat :=
  if a.sourceX < a.targetX then 1 else 0

def segSide (a : RoutingSegment) : Int :=
  if a.sourceX < a.targetX then -a.sourceX else a.sourceX

def segBefore (segs : List RoutingSegment) (i j : Nat) : Prop :=
  let a := segs.getD i default
  let b := segs.getD j default
  segClass a < segClass b ∨ (segClass a = segClass b ∧
    (segSide a < segSide b ∨ (segSide a = segSide b ∧
      (a.decl < b.decl ∨ (a.decl = b.decl ∧ (a.run < b.run ∨ (a.run = b.run ∧ i < j)))))))

instance (segs : List RoutingSegment) (i j : Nat) : Decidable (segBefore segs i j) := by
  unfold segBefore
  infer_instance

def isReturnSource (a : RoutingSegment) : Bool := a.edges.isEmpty && a.run == 0

def upColumn (a : RoutingSegment) : Int :=
  if isReturnSource a then a.targetX else a.sourceX

def downColumn (a : RoutingSegment) : Int :=
  if isReturnSource a then a.sourceX else a.targetX

def slotAbove (b a : RoutingSegment) : Bool :=
  !segStraight b && !segStraight a &&
    if b.edges.isEmpty && a.edges.isEmpty && b.targetX == a.targetX then decide (a.run < b.run)
    else decide (upColumn b = downColumn a)

def isolatedReturnSources (segs : List RoutingSegment) : Bool :=
  let (count, sourceLeft, otherRight) := segs.foldl (fun (bounds : Nat × Option Int × Option Int) a =>
    if segStraight a then bounds
    else
      let (n, lo, hi) := bounds
      if isReturnSource a then
        let x := min a.sourceX a.targetX
        (n + 1, some (min x (lo.getD x)), hi)
      else
        let x := max a.sourceX a.targetX
        (n, lo, some (max x (hi.getD x)))) (0, none, none)
  decide (2 ≤ count) &&
    match sourceLeft, otherRight with
    | some x, some y => decide (y < x)
    | _, _ => true

def slotPriority (segs : List RoutingSegment) : List RoutingSegment :=
  if isolatedReturnSources segs then
    segs.map fun a => { a with sourceX := upColumn a, targetX := downColumn a }
  else segs

def slotOrder (segs : List RoutingSegment) : List Nat :=
  let priority := slotPriority segs
  (OrderImpl.Sibling.kahnOrder (fun d c => slotAbove (segs.getD c default) (segs.getD d default))
    (fun z y => decide (segBefore priority y z)) segs.length (List.range segs.length)).reverse

def segArc (segs : List RoutingSegment) (order : List Nat) (i j : Nat) : Bool :=
  segConflict (segs.getD i default) (segs.getD j default) &&
    decide (order.idxOf i < order.idxOf j)

def kahnReady (n : Nat) (arc : Nat → Nat → Bool) (done : List Nat) (j : Nat) : Bool :=
  !done.contains j && (List.range n).all fun i => !arc i j || done.contains i

def kahnStep (n : Nat) (arc : Nat → Nat → Bool) (decl : Nat → Nat) (done : List Nat)
    (acc : Option Nat) (j : Nat) : Option Nat :=
  if kahnReady n arc done j then
    match acc with
    | none => some j
    | some v => if decl j < decl v then some j else acc
  else acc

def kahnPick (n : Nat) (arc : Nat → Nat → Bool) (decl : Nat → Nat) (done : List Nat) :
    Option Nat :=
  (List.range n).foldl (kahnStep n arc decl done) none

def kahnValue (n : Nat) (arc : Nat → Nat → Bool) (straight : Nat → Bool) (sl : Nat → Int)
    (v : Nat) : Int :=
  if straight v then -1
  else (List.range n).foldl (fun m i => if arc i v then max m (sl i + 1) else m) 0

def kahn (n : Nat) (arc : Nat → Nat → Bool) (decl : Nat → Nat) (straight : Nat → Bool) :
    Nat → List Nat → (Nat → Int) → (Nat → Int)
  | 0, _, sl => sl
  | fuel + 1, done, sl =>
    match kahnPick n arc decl done with
    | none => sl
    | some v =>
      kahn n arc decl straight fuel (v :: done)
        (fun j => if j = v then kahnValue n arc straight sl v else sl j)

def numberSlots (segs : List RoutingSegment) : Nat → Int :=
  kahn segs.length (segArc segs (slotOrder segs))
    (fun j => (segs.getD j default).decl) (fun j => segStraight (segs.getD j default))
    segs.length [] (fun _ => -1)

def numberGap (segs : List RoutingSegment) : RoutingGap :=
  let sl := numberSlots segs
  { segments := (List.range segs.length).map fun i => { segs.getD i default with slot := sl i }
    slots := (List.range segs.length).foldl
      (fun m i => if !segStraight (segs.getD i default) then max m (sl i + 1) else m) 0 }

theorem kahnReady_iff {n : Nat} {arc : Nat → Nat → Bool} {done : List Nat} {j : Nat} :
    kahnReady n arc done j = true ↔ j ∉ done ∧ ∀ i, i < n → arc i j = true → i ∈ done := by
  simp only [kahnReady, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun i hi hij => ?_⟩
    rcases h2 i hi with h | h
    · rw [h] at hij; exact absurd hij (by decide)
    · simpa using h
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun i hi => ?_⟩
    by_cases hij : arc i j = true
    · exact Or.inr (by simpa using h2 i hi hij)
    · exact Or.inl (by simpa using hij)

theorem kahnPick_fold (n : Nat) (arc : Nat → Nat → Bool) (decl : Nat → Nat) (done : List Nat) :
    ∀ (l : List Nat) (acc : Option Nat),
      (∀ v, l.foldl (kahnStep n arc decl done) acc = some v →
        acc = some v ∨ (v ∈ l ∧ kahnReady n arc done v = true)) ∧
      (l.foldl (kahnStep n arc decl done) acc = none →
        acc = none ∧ ∀ j ∈ l, kahnReady n arc done j = false)
  | [], acc => by simp
  | a :: l, acc => by
    simp only [List.foldl_cons]
    obtain ⟨ih1, ih2⟩ := kahnPick_fold n arc decl done l (kahnStep n arc decl done acc a)
    constructor
    · intro v hv
      rcases ih1 v hv with h | h
      · unfold kahnStep at h
        by_cases hr : kahnReady n arc done a = true
        · simp only [hr, ↓reduceIte] at h
          cases acc with
          | none =>
            simp only [Option.some.injEq] at h
            exact Or.inr ⟨by simp [h], by rw [← h]; exact hr⟩
          | some w =>
            simp only at h
            by_cases hd : decl a < decl w
            · simp only [hd, ↓reduceIte] at h
              simp only [Option.some.injEq] at h
              exact Or.inr ⟨by simp [h], by rw [← h]; exact hr⟩
            · simp only [hd, ↓reduceIte] at h
              exact Or.inl h
        · simp only [hr] at h
          exact Or.inl h
      · exact Or.inr ⟨List.mem_cons_of_mem _ h.1, h.2⟩
    · intro hv
      obtain ⟨h1, h2⟩ := ih2 hv
      unfold kahnStep at h1
      by_cases hr : kahnReady n arc done a = true
      · simp only [hr, ↓reduceIte] at h1
        cases acc with
        | none => simp at h1
        | some w =>
          simp only at h1
          by_cases hd : decl a < decl w
          · simp [hd] at h1
          · simp [hd] at h1
      · simp only [hr] at h1
        refine ⟨h1, fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · simpa using hr
        · exact h2 j hj

theorem kahnPick_some {n : Nat} {arc : Nat → Nat → Bool} {decl : Nat → Nat} {done : List Nat}
    {v : Nat} (h : kahnPick n arc decl done = some v) :
    v < n ∧ kahnReady n arc done v = true := by
  have := (kahnPick_fold n arc decl done (List.range n) none).1 v h
  rcases this with h | h
  · simp at h
  · exact ⟨List.mem_range.mp h.1, h.2⟩

theorem kahnPick_none {n : Nat} {arc : Nat → Nat → Bool} {decl : Nat → Nat} {done : List Nat}
    (h : kahnPick n arc decl done = none) : ∀ j, j < n → kahnReady n arc done j = false := by
  intro j hj
  exact ((kahnPick_fold n arc decl done (List.range n) none).2 h).2 j (List.mem_range.mpr hj)


theorem foldl_congr_mem {α β : Type} (f g : β → α → β) :
    ∀ (l : List α) (a : β), (∀ x ∈ l, ∀ b, f b x = g b x) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | x :: l, a, h => by
    simp only [List.foldl_cons]
    rw [h x (List.mem_cons_self) a]
    exact foldl_congr_mem f g l _ (fun y hy b => h y (List.mem_cons_of_mem _ hy) b)

def kahnFastReady (pred : Array (List Nat)) (dn : Array Bool) (j : Nat) : Bool :=
  !dn.getD j true && (pred.getD j []).all fun i => dn.getD i false

def kahnFastStep (pred : Array (List Nat)) (decl : Nat → Nat) (dn : Array Bool)
    (acc : Option Nat) (j : Nat) : Option Nat :=
  if kahnFastReady pred dn j then
    match acc with
    | none => some j
    | some v => if decl j < decl v then some j else acc
  else acc

def kahnFastPick (n : Nat) (pred : Array (List Nat)) (decl : Nat → Nat) (dn : Array Bool) :
    Option Nat :=
  (List.range n).foldl (kahnFastStep pred decl dn) none

def kahnFastValue (pred : Array (List Nat)) (straight : Nat → Bool) (sl : Array Int)
    (v : Nat) : Int :=
  if straight v then -1
  else (pred.getD v []).foldl (fun m i => max m (sl.getD i (-1) + 1)) 0

def kahnFast (n : Nat) (pred : Array (List Nat)) (decl : Nat → Nat) (straight : Nat → Bool) :
    Nat → Array Bool → Array Int → Array Int
  | 0, _, sl => sl
  | fuel + 1, dn, sl =>
    match kahnFastPick n pred decl dn with
    | none => sl
    | some v =>
      kahnFast n pred decl straight fuel (dn.set! v true)
        (sl.set! v (kahnFastValue pred straight sl v))

def kahnSlots (n : Nat) (arc : Nat → Nat → Bool) (decl : Nat → Nat) (straight : Nat → Bool) :
    Array Int :=
  kahnFast n ((List.range n).map fun j => (List.range n).filter fun i => arc i j).toArray decl
    straight n (Array.replicate n false) (Array.replicate n (-1))

structure KRel (n : Nat) (done : List Nat) (sl : Nat → Int) (dn : Array Bool)
    (sa : Array Int) : Prop where
  dget : ∀ j, j < n → dn[j]? = some (done.contains j)
  sget : ∀ j, j < n → sa[j]? = some (sl j)
  dsize : dn.size = n
  ssize : sa.size = n

theorem kahnFastReady_eq {n : Nat} {arc : Nat → Nat → Bool} {pred : Array (List Nat)}
    (hpred : ∀ j, j < n → pred.getD j [] = (List.range n).filter fun i => arc i j)
    {done : List Nat} {sl : Nat → Int} {dn : Array Bool} {sa : Array Int}
    (hR : KRel n done sl dn sa) {j : Nat} (hj : j < n) :
    kahnFastReady pred dn j = kahnReady n arc done j := by
  unfold kahnFastReady kahnReady
  rw [hpred j hj, List.all_filter]
  have h1 : dn.getD j true = done.contains j := by
    rw [Array.getD_eq_getD_getElem?, hR.dget j hj]; rfl
  rw [h1]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i hi
    have := h i hi
    have h2 : dn.getD i false = done.contains i := by
      rw [Array.getD_eq_getD_getElem?, hR.dget i hi]; rfl
    rw [h2] at this
    exact this
  · intro h i hi
    have := h i hi
    have h2 : dn.getD i false = done.contains i := by
      rw [Array.getD_eq_getD_getElem?, hR.dget i hi]; rfl
    rw [h2]
    exact this

theorem kahnFastPick_eq {n : Nat} {arc : Nat → Nat → Bool} {decl : Nat → Nat}
    {pred : Array (List Nat)}
    (hpred : ∀ j, j < n → pred.getD j [] = (List.range n).filter fun i => arc i j)
    {done : List Nat} {sl : Nat → Int} {dn : Array Bool} {sa : Array Int}
    (hR : KRel n done sl dn sa) :
    kahnFastPick n pred decl dn = kahnPick n arc decl done := by
  unfold kahnFastPick kahnPick
  apply foldl_congr_mem
  intro j hj acc
  have hjn := List.mem_range.mp hj
  unfold kahnFastStep kahnStep
  rw [kahnFastReady_eq hpred hR hjn]

theorem kahnFastValue_eq {n : Nat} {arc : Nat → Nat → Bool} {straight : Nat → Bool}
    {pred : Array (List Nat)}
    (hpred : ∀ j, j < n → pred.getD j [] = (List.range n).filter fun i => arc i j)
    {done : List Nat} {sl : Nat → Int} {dn : Array Bool} {sa : Array Int}
    (hR : KRel n done sl dn sa) {v : Nat} (hv : v < n) :
    kahnFastValue pred straight sa v = kahnValue n arc straight sl v := by
  unfold kahnFastValue kahnValue
  by_cases hs : straight v = true
  · simp [hs]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rw [hpred v hv, List.foldl_filter]
    apply foldl_congr_mem
    intro i hi m
    have hin := List.mem_range.mp hi
    have h2 : sa.getD i (-1) = sl i := by
      rw [Array.getD_eq_getD_getElem?, hR.sget i hin]; rfl
    rw [h2]

theorem kahnFast_eq {n : Nat} {arc : Nat → Nat → Bool} {decl : Nat → Nat}
    {straight : Nat → Bool} {pred : Array (List Nat)}
    (hpred : ∀ j, j < n → pred.getD j [] = (List.range n).filter fun i => arc i j) :
    ∀ (fuel : Nat) (done : List Nat) (sl : Nat → Int) (dn : Array Bool) (sa : Array Int),
      KRel n done sl dn sa → ∀ j, j < n →
        (kahnFast n pred decl straight fuel dn sa).getD j (-1) =
          kahn n arc decl straight fuel done sl j
  | 0, done, sl, dn, sa, hR, j, hj => by
    simp only [kahnFast, kahn]
    rw [Array.getD_eq_getD_getElem?, hR.sget j hj]; rfl
  | fuel + 1, done, sl, dn, sa, hR, j, hj => by
    simp only [kahnFast, kahn]
    rw [kahnFastPick_eq hpred hR]
    cases hp : kahnPick n arc decl done with
    | none =>
      simp only
      rw [Array.getD_eq_getD_getElem?, hR.sget j hj]; rfl
    | some v =>
      simp only
      obtain ⟨hvn, _⟩ := kahnPick_some hp
      have hval := kahnFastValue_eq (straight := straight) hpred hR hvn
      refine kahnFast_eq hpred fuel (v :: done)
        (fun j => if j = v then kahnValue n arc straight sl v else sl j)
        (dn.set! v true) (sa.set! v (kahnFastValue pred straight sa v)) ⟨?_, ?_, ?_, ?_⟩ j hj
      · intro k hk
        rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hR.dget k hk]
        by_cases hkv : v = k
        · subst hkv
          simp [hR.dsize, hvn]
        · have : k ≠ v := fun h => hkv h.symm
          simp [hkv, this]
      · intro k hk
        rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hR.sget k hk]
        by_cases hkv : v = k
        · subst hkv
          simp [hR.ssize, hvn, hval]
        · have : k ≠ v := fun h => hkv h.symm
          simp [hkv, this]
      · rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hR.dsize
      · rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hR.ssize

theorem kahnSlots_get {n : Nat} {arc : Nat → Nat → Bool} {decl : Nat → Nat}
    {straight : Nat → Bool} {j : Nat} (hj : j < n) :
    (kahnSlots n arc decl straight).getD j (-1) =
      kahn n arc decl straight n [] (fun _ => -1) j := by
  unfold kahnSlots
  refine kahnFast_eq (n := n) (arc := arc) ?_ n [] (fun _ => -1) _ _ ⟨?_, ?_, ?_, ?_⟩ j hj
  · intro k hk
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_range hk]
    rfl
  · intro k hk
    rw [Array.getElem?_replicate]; simp [hk]
  · intro k hk
    rw [Array.getElem?_replicate]; simp [hk]
  · simp
  · simp

def numberGapFast (segs : List RoutingSegment) : RoutingGap :=
  let sl := kahnSlots segs.length (segArc segs (slotOrder segs))
    (fun j => (segs.getD j default).decl) (fun j => segStraight (segs.getD j default))
  { segments := (List.range segs.length).map fun i =>
      { segs.getD i default with slot := sl.getD i (-1) }
    slots := (List.range segs.length).foldl
      (fun m i => if !segStraight (segs.getD i default) then max m (sl.getD i (-1) + 1) else m) 0 }

theorem numberGapFast_eq : numberGapFast = numberGap := by
  funext segs
  unfold numberGapFast numberGap
  have hs : ∀ i, i < segs.length →
      (kahnSlots segs.length (segArc segs (slotOrder segs))
        (fun j => (segs.getD j default).decl)
        (fun j => segStraight (segs.getD j default))).getD i (-1) = numberSlots segs i :=
    fun i hi => kahnSlots_get hi
  dsimp only
  congr 1
  · apply List.map_congr_left
    intro i hi
    rw [hs i (List.mem_range.mp hi)]
  · apply foldl_congr_mem
    intro i hi m
    rw [hs i (List.mem_range.mp hi)]

@[csimp] theorem numberGap_eq_numberGapFast : @numberGap = @numberGapFast :=
  numberGapFast_eq.symm

def labelsOk (p : Proper) : Bool :=
  p.nodes.all fun n => decide (n.dummy = true → 0 < n.node.h → n.label = true)


def route (p : Proper) (layers : List (List Nat)) (x : List Int) : Except LayoutError Routing :=
  if I32_MAX < (p.nodes.length : Int) ∨ I32_MAX < (p.edges.length : Int) then .error .overflow
  else if (!layersOk p layers ∨ x.length ≠ p.nodes.length) ∨ !labelsOk p then .error .domain
  else
    match mapOk (sourcePort p x) (List.range p.edges.length) with
    | .error e => .error e
    | .ok sx =>
      match mapOk (targetPort p x) (List.range p.edges.length) with
      | .error e => .error e
      | .ok tx =>
        match mapOk (runAt p x sx) (List.range p.edges.length) with
        | .error e => .error e
        | .ok sr =>
          .ok { gaps := (List.range (layers.length - 1)).map fun g =>
                  numberGap (gapSegments p sr tx g)
                sourceX := sx
                targetX := tx
                sourceRun := sr
                segment := (List.range p.edges.length).map fun i =>
                  (gapKeys p (gapOf p i)).idxOf (segKey p i) }

def edgesOf (p : Proper) (o : Nat) : List Nat :=
  (List.range p.edges.length).filter fun i => (edgeAt p i).original == o

def yAt (y : List Int) (v : Nat) : Int := y.getD v 0

def tailPortY (p : Proper) (y : List Int) (v : Nat) : Int :=
  if frameKind p v = -2 then yAt y v else yAt y v + nodeH p v

theorem tailPortY_le_bottom {p : Proper} {y : List Int} {v : Nat} (h : 0 ≤ nodeH p v) :
    tailPortY p y v ≤ yAt y v + nodeH p v := by
  unfold tailPortY
  split
  · omega
  · exact Int.le_refl _

def pieceStart (p : Proper) (y : List Int) (r : Routing) (i : Nat) : Point :=
  ⟨r.sourceX.getD i 0,
    if frameKind p (edgeAt p i).tail = -2 then yAt y (edgeAt p i).tail
    else yAt y (edgeAt p i).tail + nodeH p (edgeAt p i).tail⟩

def pieceEnd (p : Proper) (y : List Int) (r : Routing) (i : Nat) : Point :=
  ⟨r.targetX.getD i 0, yAt y (edgeAt p i).head⟩

def midOf (p : Proper) (slot : Int) (top heights : List Int) (r : Routing) (i : Nat) : Int :=
  top.getD (gapOf p i) 0 + heights.getD (gapOf p i) 0 +
    slot * (((r.gaps.getD (gapOf p i) default).segments.getD (r.segment.getD i 0) default).slot + 1) +
    Int.fdiv slot 2

def runOf (r : Routing) (i : Nat) : Int := r.sourceRun.getD i 0

def pieceOf (p : Proper) (slot : Int) (y top heights : List Int) (r : Routing) (i : Nat) :
    Except LayoutError (List Point) :=
  if I32_MAX < (pieceStart p y r i).y then .error .overflow
  else if runOf r i = (pieceEnd p y r i).x then
    .ok [pieceStart p y r i, ⟨runOf r i, (pieceStart p y r i).y⟩, pieceEnd p y r i]
  else if I32_MAX < midOf p slot top heights r i then .error .overflow
  else
    .ok [pieceStart p y r i, ⟨runOf r i, (pieceStart p y r i).y⟩,
      ⟨runOf r i, midOf p slot top heights r i⟩,
      ⟨(pieceEnd p y r i).x, midOf p slot top heights r i⟩, pieceEnd p y r i]

def dedupFrom (last : Point) : List Point → List Point
  | [] => []
  | q :: qs => if q = last then dedupFrom last qs else q :: dedupFrom q qs

def dedup : List Point → List Point
  | [] => []
  | q :: qs => q :: dedupFrom q qs

def routeOf (p : Proper) (slot : Int) (y top heights : List Int) (r : Routing) (o : Nat) :
    Except LayoutError EdgeRoute :=
  match mapOk (pieceOf p slot y top heights r) (edgesOf p o) with
  | .error e => .error e
  | .ok pcs => .ok ⟨o, dedup pcs.flatten⟩

def routePointsWith (slot : Int) (p : Proper) (layers : List (List Nat)) (x y top : List Int)
    (r : Routing) : Except LayoutError (List EdgeRoute) :=
  if I32_MAX < (p.nodes.length : Int) ∨ I32_MAX < (p.edges.length : Int) then .error .overflow
  else if !layersOk p layers ∨ x.length ≠ p.nodes.length ∨ y.length ≠ p.nodes.length ∨
      top.length ≠ layers.length ∨ slot < 1 then .error .domain
  else
    mapOk (routeOf p slot y top (layers.map (layerHeight p)) r) (List.range p.chains.length)

def pairsAll (P : Point → Point → Prop) : List Point → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => P p q ∧ pairsAll P (q :: rest)

theorem isOrthogonal_iff :
    ∀ l : List Point, Polyline.isOrthogonal l = true ↔
      pairsAll (fun p q => p.x = q.x ∨ p.y = q.y) l
  | [] => by simp [Polyline.isOrthogonal, pairsAll]
  | [_] => by simp [Polyline.isOrthogonal, pairsAll]
  | p :: q :: rest => by
    rw [Polyline.isOrthogonal_cons]
    simp only [pairsAll, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rw [isOrthogonal_iff (q :: rest)]

theorem allSegsMiss_iff (R : Rect) :
    ∀ l : List Point, Polyline.allSegsMiss l R ↔
      pairsAll (fun p q => Polyline.segMisses p q R) l
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | p :: q :: rest => by
    simp only [Polyline.allSegsMiss, pairsAll]
    rw [allSegsMiss_iff R (q :: rest)]

theorem pairsAll_dedupFrom (P : Point → Point → Prop) :
    ∀ (qs : List Point) (last : Point), pairsAll P (last :: qs) →
      pairsAll P (last :: dedupFrom last qs)
  | [], last, _ => by simp [dedupFrom, pairsAll]
  | q :: qs, last, h => by
    by_cases hq : q = last
    · subst hq
      simp only [dedupFrom, ite_true]
      exact pairsAll_dedupFrom P qs q h.2
    · simp only [dedupFrom, hq, ite_false]
      exact ⟨h.1, pairsAll_dedupFrom P qs q h.2⟩

theorem pairsAll_dedup (P : Point → Point → Prop) :
    ∀ l : List Point, pairsAll P l → pairsAll P (dedup l)
  | [], _ => by simp [dedup, pairsAll]
  | q :: qs, h => by
    simp only [dedup]
    exact pairsAll_dedupFrom P qs q h

theorem dedup_head (l : List Point) : (dedup l).head? = l.head? := by
  cases l <;> simp [dedup]

theorem dedupFrom_getLast (last : Point) :
    ∀ qs : List Point, (last :: dedupFrom last qs).getLast? = (last :: qs).getLast?
  | [] => by simp [dedupFrom]
  | q :: qs => by
    by_cases hq : q = last
    · subst hq
      simp only [dedupFrom, ite_true]
      rw [dedupFrom_getLast q qs]
      cases qs <;> simp
    · simp only [dedupFrom, hq, ite_false]
      have := dedupFrom_getLast q qs
      rw [List.getLast?_cons_cons, this]
      cases qs <;> simp

theorem dedup_getLast (l : List Point) : (dedup l).getLast? = l.getLast? := by
  cases l with
  | nil => simp [dedup]
  | cons q qs => simp only [dedup]; exact dedupFrom_getLast q qs

def Zipped {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Zipped R as bs
  | _, _ => False

theorem mapOk_zipped {α β : Type} (f : α → Except LayoutError β) :
    ∀ (l : List α) (ys : List β), mapOk f l = .ok ys → Zipped (fun a b => f a = .ok b) l ys
  | [], ys, h => by
    simp only [mapOk, Except.ok.injEq] at h
    subst h
    trivial
  | a :: as, ys, h => by
    simp only [mapOk] at h
    split at h
    · simp at h
    · next b hb =>
      split at h
      · simp at h
      · next bs hbs =>
        simp only [Except.ok.injEq] at h
        subst h
        exact ⟨hb, mapOk_zipped f as bs hbs⟩

theorem mapOk_length {α β : Type} (f : α → Except LayoutError β) :
    ∀ (l : List α) (ys : List β), mapOk f l = .ok ys → ys.length = l.length
  | [], ys, h => by
    simp only [mapOk, Except.ok.injEq] at h
    subst h
    rfl
  | a :: as, ys, h => by
    simp only [mapOk] at h
    split at h
    · simp at h
    · next b hb =>
      split at h
      · simp at h
      · next bs hbs =>
        simp only [Except.ok.injEq] at h
        subst h
        simp [mapOk_length f as bs hbs]

theorem mapOk_mem {α β : Type} (f : α → Except LayoutError β) :
    ∀ (l : List α) (ys : List β), mapOk f l = .ok ys → ∀ y ∈ ys, ∃ a ∈ l, f a = .ok y
  | [], ys, h => by
    simp only [mapOk, Except.ok.injEq] at h
    subst h
    simp
  | a :: as, ys, h => by
    simp only [mapOk] at h
    split at h
    · simp at h
    · next b hb =>
      split at h
      · simp at h
      · next bs hbs =>
        simp only [Except.ok.injEq] at h
        subst h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨a, by simp, hb⟩
        · obtain ⟨a', ha', hf⟩ := mapOk_mem f as bs hbs y hy
          exact ⟨a', by simp [ha'], hf⟩

theorem mapOk_getElem {α β : Type} (f : α → Except LayoutError β) :
    ∀ (l : List α) (ys : List β), mapOk f l = .ok ys →
      ∀ (i : Nat) (hi : i < l.length), ∃ b, ys[i]? = some b ∧ f l[i] = .ok b
  | [], ys, h, i, hi => by simp at hi
  | a :: as, ys, h, i, hi => by
    simp only [mapOk] at h
    split at h
    · simp at h
    · next b hb =>
      split at h
      · simp at h
      · next bs hbs =>
        simp only [Except.ok.injEq] at h
        subst h
        cases i with
        | zero => exact ⟨b, by simp, by simpa using hb⟩
        | succ i =>
          obtain ⟨b', h1, h2⟩ := mapOk_getElem f as bs hbs i (by simpa using hi)
          exact ⟨b', by simpa using h1, by simpa using h2⟩

def chainRel (R : Nat → Nat → Prop) : List Nat → Prop
  | [] => True
  | [_] => True
  | i :: j :: rest => R i j ∧ chainRel R (j :: rest)

theorem pairsAll_append_of (P : Point → Point → Prop) :
    ∀ (A B : List Point) (a b : Point), A.getLast? = some a → B.head? = some b →
      pairsAll P A → P a b → pairsAll P B → pairsAll P (A ++ B)
  | [], B, a, b, hA, _, _, _, _ => by simp at hA
  | [c], B, a, b, hA, hB, _, hab, hPB => by
    simp at hA
    subst hA
    cases B with
    | nil => simp at hB
    | cons b' B' =>
      simp at hB
      subst hB
      exact ⟨hab, hPB⟩
  | c :: d :: A'', B, a, b, hA, hB, hPA, hab, hPB => by
    have hA' : (d :: A'').getLast? = some a := by
      rw [List.getLast?_cons_cons] at hA
      exact hA
    have := pairsAll_append_of P (d :: A'') B a b hA' hB hPA.2 hab hPB
    exact ⟨hPA.1, this⟩


end RouteImpl
end Layered
end Elegant
