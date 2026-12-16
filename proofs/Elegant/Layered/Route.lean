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

private def soleLabelPort? (p : Proper) (x : List Int) (v : Nat) (ns : List Nat)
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

theorem pairsAll_flatten_of (P : Point → Point → Prop) (S E : Nat → Point)
    (R : Nat → Nat → Prop) (hR : ∀ i j, R i j → P (E i) (S j)) :
    ∀ (es : List Nat) (pcs : List (List Point)),
      Zipped (fun i pc => pc.head? = some (S i) ∧ pc.getLast? = some (E i) ∧ pairsAll P pc) es pcs →
      chainRel R es → pairsAll P pcs.flatten
  | [], pcs, hz, _ => by
    cases pcs with
    | nil => simp [pairsAll]
    | cons _ _ => exact hz.elim
  | [i], pcs, hz, _ => by
    cases pcs with
    | nil => exact hz.elim
    | cons pc pcs' =>
      cases pcs' with
      | nil => simpa using hz.1.2.2
      | cons _ _ => exact hz.2.elim
  | i :: j :: rest, pcs, hz, hc => by
    cases pcs with
    | nil => exact hz.elim
    | cons pc pcs' =>
      cases pcs' with
      | nil => exact hz.2.elim
      | cons pc2 pcs'' =>
        have ih := pairsAll_flatten_of P S E R hR (j :: rest) (pc2 :: pcs'') hz.2 hc.2
        have hhead : (pc2 :: pcs'').flatten.head? = some (S j) := by
          have := hz.2.1.1
          cases hpc2 : pc2 with
          | nil => rw [hpc2] at this; simp at this
          | cons q qs =>
            rw [hpc2] at this
            simp at this
            simp [this]
        show pairsAll P (pc ++ (pc2 :: pcs'').flatten)
        exact pairsAll_append_of P pc _ (E i) (S j) hz.1.2.1 hhead hz.1.2.2 (hR i j hc.1) ih
theorem foldl_cmax_ge (g : Nat → Int) (P : Nat → Bool) :
    ∀ (l : List Nat) (m : Int), m ≤ l.foldl (fun m i => if P i then max m (g i) else m) m
  | [], m => Int.le_refl m
  | a :: l, m => by
    simp only [List.foldl_cons]
    have h1 := foldl_cmax_ge g P l (if P a then max m (g a) else m)
    have h2 : m ≤ (if P a then max m (g a) else m) := by
      split <;> omega
    exact Int.le_trans h2 h1

theorem foldl_cmax_ge_mem (g : Nat → Int) (P : Nat → Bool) :
    ∀ (l : List Nat) (m : Int) (i : Nat), i ∈ l → P i = true →
      g i ≤ l.foldl (fun m i => if P i then max m (g i) else m) m
  | [], m, i, h, _ => by simp at h
  | a :: l, m, i, h, hp => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with hia | hil
    · have h1 := foldl_cmax_ge g P l (if P a then max m (g a) else m)
      have h2 : g i ≤ (if P a then max m (g a) else m) := by
        rw [hia]
        rw [hia] at hp
        simp only [hp, ↓reduceIte]
        omega
      exact Int.le_trans h2 h1
    · exact foldl_cmax_ge_mem g P l _ i hil hp

theorem exists_min_mem (lt : Nat → Nat → Prop) (hirr : ∀ i, ¬ lt i i)
    (htrans : ∀ i j k, lt i j → lt j k → lt i k) :
    ∀ (L : List Nat), L ≠ [] → ∃ m ∈ L, ∀ x ∈ L, ¬ lt x m
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun x hx => by
      have : x = a := by simpa using hx
      subst this
      exact hirr x⟩
  | a :: b :: L, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_min_mem lt hirr htrans (b :: L) (by simp)
    by_cases hlt : lt a m
    · refine ⟨a, by simp, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hirr x
      · intro hxa
        exact hmin x hx (htrans x a m hxa hlt)
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hlt
      · exact hmin x hx

theorem exists_ready {n : Nat} {arc : Nat → Nat → Bool} (lt : Nat → Nat → Prop)
    (hirr : ∀ i, ¬ lt i i) (htrans : ∀ i j k, lt i j → lt j k → lt i k)
    (harc : ∀ i j, arc i j = true → lt i j) (done : List Nat) {j0 : Nat} (hj0 : j0 < n)
    (hnd : j0 ∉ done) : ∃ j, j < n ∧ kahnReady n arc done j = true := by
  have hne : (List.range n).filter (fun j => !done.contains j) ≠ [] := by
    intro h
    have : j0 ∈ (List.range n).filter (fun j => !done.contains j) := by
      simp [List.mem_filter, List.mem_range, hj0, hnd]
    rw [h] at this
    simp at this
  obtain ⟨m, hm, hmin⟩ := exists_min_mem lt hirr htrans _ hne
  simp only [List.mem_filter, List.mem_range, Bool.not_eq_true'] at hm hmin
  have hmd : m ∉ done := fun h => by
    have h2 := List.contains_iff_mem.mpr h
    have h3 := hm.2
    rw [h2] at h3
    exact absurd h3 (by decide)
  refine ⟨m, hm.1, kahnReady_iff.mpr ⟨hmd, fun i hi hij => ?_⟩⟩
  refine Classical.byContradiction fun hnot => ?_
  exact hmin i ⟨hi, Bool.eq_false_iff.mpr (fun h => hnot (List.contains_iff_mem.mp h))⟩
    (harc i m hij)

structure KInv (n : Nat) (arc : Nat → Nat → Bool) (straight : Nat → Bool) (done : List Nat)
    (sl : Nat → Int) : Prop where
  nodup : done.Nodup
  lt_n : ∀ j ∈ done, j < n
  arcs : ∀ j ∈ done, ∀ i, i < n → arc i j = true → i ∈ done ∧ sl i + 1 ≤ sl j
  nonneg : ∀ j ∈ done, straight j = false → 0 ≤ sl j

theorem kinv_step {n : Nat} {arc : Nat → Nat → Bool} {straight : Nat → Bool}
    (harc : ∀ i j, arc i j = true → straight i = false ∧ straight j = false)
    {done : List Nat} {sl : Nat → Int} {v : Nat} (hI : KInv n arc straight done sl)
    (hr : kahnReady n arc done v = true) (hv : v < n) :
    KInv n arc straight (v :: done)
      (fun j => if j = v then kahnValue n arc straight sl v else sl j) := by
  obtain ⟨hvn, hpre⟩ := kahnReady_iff.mp hr
  have hne : ∀ k ∈ done, k ≠ v := fun k hk h => hvn (h ▸ hk)
  refine ⟨List.nodup_cons.mpr ⟨hvn, hI.nodup⟩, ?_, ?_, ?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with hj | hj
    · rw [hj]; exact hv
    · exact hI.lt_n j hj
  · intro j hj i hi hij
    by_cases hjv : j = v
    · have hij' : arc i v = true := by rw [← hjv]; exact hij
      have hid := hpre i hi hij'
      have hiv : i ≠ v := hne i hid
      have hs : straight v = false := (harc i v hij').2
      refine ⟨List.mem_cons_of_mem _ hid, ?_⟩
      have hval : sl i + 1 ≤ kahnValue n arc straight sl v := by
        unfold kahnValue
        rw [hs]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact foldl_cmax_ge_mem (fun i => sl i + 1) (fun i => arc i v) (List.range n) 0 i
          (List.mem_range.mpr hi) hij'
      simp [hjv, hiv, hval]
    · have hjd : j ∈ done := (List.mem_cons.mp hj).resolve_left hjv
      obtain ⟨hid, hle⟩ := hI.arcs j hjd i hi hij
      refine ⟨List.mem_cons_of_mem _ hid, ?_⟩
      have hiv := hne i hid
      simp only [hiv, hjv, ↓reduceIte]
      exact hle
  · intro j hj hsj
    by_cases hjv : j = v
    · have hs : straight v = false := by rw [← hjv]; exact hsj
      have h0 : 0 ≤ kahnValue n arc straight sl v := by
        unfold kahnValue
        rw [hs]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact foldl_cmax_ge (fun i => sl i + 1) (fun i => arc i v) (List.range n) 0
      simpa [hjv] using h0
    · have hjd : j ∈ done := (List.mem_cons.mp hj).resolve_left hjv
      simp only [hjv, ↓reduceIte]
      exact hI.nonneg j hjd hsj

theorem kinv_conclude {n : Nat} {arc : Nat → Nat → Bool} {straight : Nat → Bool}
    {done : List Nat} {sl : Nat → Int} (hI : KInv n arc straight done sl)
    (hall : ∀ j, j < n → j ∈ done) :
    (∀ j, j < n → ∀ i, i < n → arc i j = true → sl i + 1 ≤ sl j) ∧
      (∀ j, j < n → straight j = false → 0 ≤ sl j) :=
  ⟨fun j hj i hi h => (hI.arcs j (hall j hj) i hi h).2,
   fun j hj hs => hI.nonneg j (hall j hj) hs⟩

theorem kahn_spec {n : Nat} {arc : Nat → Nat → Bool} {decl : Nat → Nat}
    {straight : Nat → Bool} (lt : Nat → Nat → Prop) (hirr : ∀ i, ¬ lt i i)
    (htrans : ∀ i j k, lt i j → lt j k → lt i k) (harc_lt : ∀ i j, arc i j = true → lt i j)
    (harc : ∀ i j, arc i j = true → straight i = false ∧ straight j = false) :
    ∀ (fuel : Nat) (done : List Nat) (sl : Nat → Int), KInv n arc straight done sl →
      n ≤ done.length + fuel →
      (∀ j, j < n → ∀ i, i < n → arc i j = true →
        kahn n arc decl straight fuel done sl i + 1 ≤ kahn n arc decl straight fuel done sl j) ∧
      (∀ j, j < n → straight j = false →
        0 ≤ kahn n arc decl straight fuel done sl j)
  | 0, done, sl, hI, hlen => by
    have hall : ∀ j, j < n → j ∈ done := by
      intro j hj
      refine Classical.byContradiction fun hnot => ?_
      have hnd : (j :: done).Nodup := List.nodup_cons.mpr ⟨hnot, hI.nodup⟩
      have hsub : (j :: done) ⊆ List.range n := by
        intro k hk
        rcases List.mem_cons.mp hk with hk | hk
        · rw [hk]; exact List.mem_range.mpr hj
        · exact List.mem_range.mpr (hI.lt_n k hk)
      have := hnd.length_le_of_subset hsub
      simp at this
      omega
    simpa [kahn] using kinv_conclude hI hall
  | fuel + 1, done, sl, hI, hlen => by
    simp only [kahn]
    cases hp : kahnPick n arc decl done with
    | none =>
      have hall : ∀ j, j < n → j ∈ done := by
        intro j hj
        refine Classical.byContradiction fun hnot => ?_
        obtain ⟨k, hk, hrk⟩ := exists_ready lt hirr htrans harc_lt done hj hnot
        have := kahnPick_none hp k hk
        rw [hrk] at this
        exact absurd this (by decide)
      exact kinv_conclude hI hall
    | some v =>
      obtain ⟨hvn, hrv⟩ := kahnPick_some hp
      have hI' := kinv_step harc hI hrv hvn
      exact kahn_spec lt hirr htrans harc_lt harc fuel (v :: done) _ hI' (by
        simp only [List.length_cons]; omega)

theorem segStraight_false {a : RoutingSegment} :
    segStraight a = false ↔ a.sourceX ≠ a.targetX := by
  simp [segStraight]

theorem segClass_spec (a : RoutingSegment) :
    (a.sourceX < a.targetX ∧ segClass a = 1 ∧ segSide a = -a.sourceX) ∨
      (¬ a.sourceX < a.targetX ∧ segClass a = 0 ∧ segSide a = a.sourceX) := by
  by_cases h : a.sourceX < a.targetX
  · exact Or.inl ⟨h, by simp [segClass, h], by simp [segSide, h]⟩
  · exact Or.inr ⟨h, by simp [segClass, h], by simp [segSide, h]⟩

theorem slotPriority_source_before {segs : List RoutingSegment} {i j : Nat} {a b : RoutingSegment}
    (h : isolatedReturnSources segs = true) (hi : segs[i]? = some a) (hj : segs[j]? = some b)
    (ha : isReturnSource a = true ∧ a.sourceX < a.targetX)
    (hb : isReturnSource b = true ∧ b.sourceX < b.targetX)
    (hne : a.targetX ≠ b.targetX) :
    segBefore (slotPriority segs) i j ↔ a.targetX < b.targetX := by
  have hna : ¬ a.targetX < a.sourceX := by omega
  have hnb : ¬ b.targetX < b.sourceX := by omega
  simp only [segBefore, slotPriority, h, ↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_map, hi, hj, Option.map_some, Option.getD_some]
  simp [segClass, segSide, upColumn, downColumn, ha.1, hb.1, hna, hnb, hne]

theorem mem_slotOrder (segs : List RoutingSegment) {i : Nat} (hi : i < segs.length) :
    i ∈ slotOrder segs := by
  simp only [slotOrder, List.mem_reverse]
  exact (OrderImpl.kahnOrder_perm _ _ segs.length (List.range segs.length) (by simp)).mem_iff.mpr
    (List.mem_range.mpr hi)

theorem segArc_lt {segs : List RoutingSegment} {order : List Nat} {i j : Nat}
    (h : segArc segs order i j = true) : order.idxOf i < order.idxOf j := by
  simp only [segArc, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem segArc_straight {segs : List RoutingSegment} {order : List Nat} {i j : Nat}
    (h : segArc segs order i j = true) :
    segStraight (segs.getD i default) = false ∧ segStraight (segs.getD j default) = false := by
  simp only [segArc, segConflict, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1, h.1.1.2⟩

theorem segConflict_comm {a b : RoutingSegment} (h : segConflict a b = true) :
    segConflict b a = true := by
  simp only [segConflict, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨⟨h2, h1⟩, by omega⟩

theorem numberSlots_spec (segs : List RoutingSegment) :
    (∀ i j, i < segs.length → j < segs.length → segArc segs (slotOrder segs) i j = true →
      numberSlots segs i + 1 ≤ numberSlots segs j) ∧
    (∀ j, j < segs.length → segStraight (segs.getD j default) = false →
      0 ≤ numberSlots segs j) := by
  have key := kahn_spec (n := segs.length)
    (arc := segArc segs (slotOrder segs))
    (decl := fun j => (segs.getD j default).decl)
    (straight := fun j => segStraight (segs.getD j default))
    (fun i j => (slotOrder segs).idxOf i < (slotOrder segs).idxOf j)
    (fun _ h => Nat.lt_irrefl _ h)
    (fun _ _ _ h1 h2 => Nat.lt_trans h1 h2)
    (fun _ _ h => segArc_lt h)
    (fun _ _ h => segArc_straight h) segs.length [] (fun _ => -1)
    ⟨List.nodup_nil, fun j hj => by simp at hj, fun j hj => by simp at hj,
      fun j hj => by simp at hj⟩
    (by simp)
  exact ⟨fun i j hi hj h => key.1 j hj i hi h, key.2⟩

theorem mem_numberGap_segments {segs : List RoutingSegment} {s : RoutingSegment}
    (h : s ∈ (numberGap segs).segments) :
    ∃ i, i < segs.length ∧ s = { segs.getD i default with slot := numberSlots segs i } := by
  simp only [numberGap, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, hi, rfl⟩

theorem numberGap_slots_nonneg (segs : List RoutingSegment) : 0 ≤ (numberGap segs).slots :=
  foldl_cmax_ge (fun i => numberSlots segs i + 1)
    (fun i => !segStraight (segs.getD i default)) (List.range segs.length) 0

theorem numberGap_slots_ge {segs : List RoutingSegment} {i : Nat} (hi : i < segs.length)
    (hs : segStraight (segs.getD i default) = false) :
    numberSlots segs i + 1 ≤ (numberGap segs).slots :=
  foldl_cmax_ge_mem (fun i => numberSlots segs i + 1)
    (fun i => !segStraight (segs.getD i default)) (List.range segs.length) 0 i
    (List.mem_range.mpr hi) (by rw [hs]; rfl)

theorem numberGap_slot_bounds {segs : List RoutingSegment} {i : Nat}
    (hi : i < segs.length) (hs : segStraight (segs.getD i default) = false) :
    0 ≤ numberSlots segs i ∧ numberSlots segs i + 1 ≤ (numberGap segs).slots :=
  ⟨(numberSlots_spec segs).2 i hi hs, numberGap_slots_ge hi hs⟩

theorem numberGap_separates (segs : List RoutingSegment) {i j : Nat}
    (hi : i < segs.length) (hj : j < segs.length) (hne : i ≠ j)
    (hc : segConflict (segs.getD i default) (segs.getD j default) = true) :
    numberSlots segs i ≠ numberSlots segs j := by
  have hpos : (slotOrder segs).idxOf i ≠ (slotOrder segs).idxOf j := fun h =>
    hne (OrderImpl.idxOf_inj_of_mem (mem_slotOrder segs hi) (mem_slotOrder segs hj) h)
  rcases Nat.lt_or_gt_of_ne hpos with h | h
  · have harc : segArc segs (slotOrder segs) i j = true := by
      simp only [segArc, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hc, h⟩
    have := (numberSlots_spec segs).1 i j hi hj harc
    omega
  · have harc : segArc segs (slotOrder segs) j i = true := by
      simp only [segArc, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨segConflict_comm hc, h⟩
    have := (numberSlots_spec segs).1 j i hj hi harc
    omega


theorem layersOk_spec {p : Proper} {layers : List (List Nat)} (h : layersOk p layers = true) :
    p.rank.length = p.nodes.length ∧
    (∀ v, v < p.nodes.length → 0 ≤ nodeW p v ∧ 0 ≤ nodeH p v) ∧
    (∀ (k : Nat) (l : List Nat), layers[k]? = some l → ∀ v ∈ l,
      v < p.nodes.length ∧ rk p.rank v = (k : Int)) ∧
    (∀ v, v < p.nodes.length →
      ∃ l, layers[(rk p.rank v).toNat]? = some l ∧ v ∈ l ∧ 0 ≤ rk p.rank v) ∧
    (∀ i, i < p.edges.length → (edgeAt p i).tail < p.nodes.length ∧
      (edgeAt p i).head < p.nodes.length ∧
      rk p.rank (edgeAt p i).head = rk p.rank (edgeAt p i).tail + 1) := by
  unfold layersOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨hlen, hsz⟩, hlay⟩, _⟩, hcov⟩, hedge⟩ := h
  have hsz' : ∀ nd ∈ p.nodes,
      0 ≤ nd.node.w ∧ nd.node.w ≤ I32_MAX ∧ 0 ≤ nd.node.h ∧ nd.node.h ≤ I32_MAX := by
    simpa [sizesOk, List.all_eq_true] using hsz
  have hlay' : ∀ (k : Nat) (l : List Nat), layers[k]? = some l → ∀ v ∈ l,
      v < p.nodes.length ∧ rk p.rank v = (k : Int) := by
    intro k l hkl v hv
    have hk : k < layers.length := (List.getElem?_eq_some_iff.mp hkl).1
    have hg : layers.getD k [] = l := by simp [List.getD_eq_getElem?_getD, hkl]
    exact hlay k hk v (by rw [hg]; exact hv)
  refine ⟨hlen, ?_, hlay', ?_, ?_⟩
  · intro v hv
    have hm := hsz' (p.nodes[v]) (List.getElem_mem hv)
    have hn : p.nodes[v]? = some p.nodes[v] := List.getElem?_eq_getElem hv
    simp only [nodeW, nodeH, hn]
    exact ⟨hm.1, hm.2.2.1⟩
  · intro v hv
    obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp (hcov v hv)
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hl
    have := hlay' k l hk v hvl
    have hk' : (rk p.rank v).toNat = k := by omega
    exact ⟨l, by rw [hk']; exact hk, hvl, by omega⟩
  · intro i hi
    have hmem : edgeAt p i ∈ p.edges := by
      have : edgeAt p i = p.edges[i] := by
        simp [edgeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [this]
      exact List.getElem_mem hi
    exact hedge _ hmem

theorem mapOk_range_getD {f : Nat → Except LayoutError Int} {m : Nat} {ys : List Int}
    (h : mapOk f (List.range m) = .ok ys) :
    ys.length = m ∧ ∀ i, i < m → f i = .ok (ys.getD i 0) := by
  refine ⟨by simpa using mapOk_length f _ ys h, fun i hi => ?_⟩
  obtain ⟨b, hb, hf⟩ := mapOk_getElem f (List.range m) ys h i (by simpa using hi)
  have hb' : ys.getD i 0 = b := by simp [List.getD_eq_getElem?_getD, hb]
  rw [hb']
  simpa using hf

theorem route_spec {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (h : route p layers x = .ok r) :
    layersOk p layers = true ∧ x.length = p.nodes.length ∧
    r.sourceX.length = p.edges.length ∧ r.targetX.length = p.edges.length ∧
    (∀ i, i < p.edges.length → sourcePort p x i = .ok (r.sourceX.getD i 0) ∧
        targetPort p x i = .ok (r.targetX.getD i 0)) ∧
    r.gaps = (List.range (layers.length - 1)).map
      (fun g => numberGap (gapSegments p r.sourceRun r.targetX g)) ∧
    r.segment = (List.range p.edges.length).map
      (fun i => (gapKeys p (gapOf p i)).idxOf (segKey p i)) := by
  unfold route at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · next h2 =>
      split at h
      · simp at h
      · next sx hsx =>
        split at h
        · simp at h
        · next tx htx =>
          split at h
          · simp at h
          · next sr hsr =>
            simp only [Except.ok.injEq] at h
            subst h
            have hl : layersOk p layers = true := by
              refine Classical.byContradiction fun hc => ?_
              exact h2 (Or.inl (Or.inl (by simpa using hc)))
            have hx : x.length = p.nodes.length := by
              refine Classical.byContradiction fun hc => ?_
              exact h2 (Or.inl (Or.inr hc))
            obtain ⟨hsl, hs⟩ := mapOk_range_getD hsx
            obtain ⟨htl, ht⟩ := mapOk_range_getD htx
            exact ⟨hl, hx, hsl, htl, fun i hi => ⟨hs i hi, ht i hi⟩, rfl, rfl⟩

theorem route_labelsOk {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (h : route p layers x = .ok r) : labelsOk p = true := by
  unfold route at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · next hguard =>
      refine Classical.byContradiction fun hc => ?_
      exact hguard (Or.inr (by simpa using hc))

theorem route_dummy_label {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r) {v : Nat} {nd : ProperNode}
    (hn : p.nodes[v]? = some nd) (hd : nd.dummy = true) (hh : 0 < nodeH p v) :
    nd.label = true := by
  have hgood := route_labelsOk hr
  simp only [labelsOk, List.all_eq_true, decide_eq_true_eq] at hgood
  have hh' : 0 < nd.node.h := by simpa [nodeH, hn] using hh
  exact hgood nd (List.mem_of_getElem? hn) hd hh'

theorem runAt_eq {p : Proper} {x sx : List Int} {i : Nat} {a : Int}
    (h : runAt p x sx i = .ok a) : a = runCoord p x sx i := by
  unfold runAt at h
  split at h
  · simp at h
  · simp only [Except.ok.injEq] at h
    exact h.symm

theorem route_run_spec {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (h : route p layers x = .ok r) :
    r.sourceRun.length = p.edges.length ∧
    ∀ i, i < p.edges.length → r.sourceRun.getD i 0 = runCoord p x r.sourceX i := by
  unfold route at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · next sx hsx =>
        split at h
        · simp at h
        · next tx htx =>
          split at h
          · simp at h
          · next sr hsr =>
            simp only [Except.ok.injEq] at h
            subst h
            obtain ⟨hrl, hr⟩ := mapOk_range_getD hsr
            exact ⟨hrl, fun i hi => runAt_eq (hr i hi)⟩

theorem portAt_eq {p : Proper} {x : List Int} {v : Nat} {es : List Nat} {i : Nat} {a : Int}
    (h : portAt p x v es i = .ok a) : a = portCoord p x v es i := by
  unfold portAt at h
  split at h
  · simp at h
  · simp only [Except.ok.injEq] at h
    exact h.symm

private theorem defaultPort_bounds {left w : Int} {k j : Nat}
    (hw : 0 ≤ w) (hj : j < k) :
    left ≤ left + Int.fdiv (((j : Int) + 1) * w) ((k : Int) + 1) ∧
      left + Int.fdiv (((j : Int) + 1) * w) ((k : Int) + 1) ≤ left + w := by
  have h1 : 0 ≤ Int.fdiv (((j : Int) + 1) * w) ((k : Int) + 1) :=
    Int.fdiv_nonneg (Int.mul_nonneg (by omega) hw) (by omega)
  have h2 : Int.fdiv (((j : Int) + 1) * w) ((k : Int) + 1) ≤ w := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    apply Int.ediv_le_of_le_mul (by omega)
    have hmul : ((j : Int) + 1) * w ≤ ((k : Int) + 1) * w :=
      Int.mul_le_mul_of_nonneg_right (by omega) hw
    rw [Int.mul_comm w]
    exact hmul
  omega

theorem fanStep_bounds {left w sep prev : Int} {k j : Nat} {cand : Option Int}
    (hw : 0 ≤ w) (hj : j < k) :
    left ≤ fanStep left w sep k j prev cand ∧
      fanStep left w sep k j prev cand ≤ left + w := by
  cases cand with
  | none =>
    simp only [fanStep]
    exact defaultPort_bounds hw hj
  | some c =>
    by_cases hc : left + max 1 (Int.fdiv w 8) ≤ c ∧
        c ≤ left + w - max 1 (Int.fdiv w 8) ∧ (j = 0 ∨ sep ≤ c - prev) ∧
        (k ≤ j + 1 ∨ sep ≤
          left + Int.fdiv (((j : Int) + 2) * w) ((k : Int) + 1) - c)
    · have h1 : left + max 1 (Int.fdiv w 8) ≤ c := hc.1
      have h2 : c ≤ left + w - max 1 (Int.fdiv w 8) := hc.2.1
      have hinset : 1 ≤ max 1 (Int.fdiv w 8) := Int.le_max_left 1 _
      simp only [fanStep]
      rw [ite_eq_left hc]
      omega
    · simp only [fanStep, hc, ite_false]
      exact defaultPort_bounds hw hj

theorem fanStep_candidate {left w sep prev c : Int} {k j : Nat} {cand : Option Int}
    (h : fanStep left w sep k j prev cand = c)
    (hdeflt : c ≠ left + Int.fdiv (((j : Int) + 1) * w) ((k : Int) + 1)) :
    cand = some c ∧
    left + max 1 (Int.fdiv w 8) ≤ c ∧ c ≤ left + w - max 1 (Int.fdiv w 8) ∧
    (j = 0 ∨ sep ≤ c - prev) ∧
    (k ≤ j + 1 ∨ sep ≤
      left + Int.fdiv (((j : Int) + 2) * w) ((k : Int) + 1) - c) := by
  cases cand with
  | none =>
    simp only [fanStep] at h
    exact absurd h.symm hdeflt
  | some a =>
    by_cases ha : left + max 1 (Int.fdiv w 8) ≤ a ∧
        a ≤ left + w - max 1 (Int.fdiv w 8) ∧ (j = 0 ∨ sep ≤ a - prev) ∧
        (k ≤ j + 1 ∨ sep ≤
          left + Int.fdiv (((j : Int) + 2) * w) ((k : Int) + 1) - a)
    · simp only [fanStep] at h
      rw [ite_eq_left ha] at h
      subst h
      exact ⟨rfl, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2⟩
    · simp only [fanStep, ha, ite_false] at h
      exact absurd h.symm hdeflt

theorem fanPortFor_bounds {p : Proper} {x : List Int} {v : Nat} {es : List Nat}
    {left w sep : Int} {k u : Nat} {ns : List Nat} {j : Nat} {prev : Int}
    (hw : 0 ≤ w) (hjk : j + ns.length ≤ k) (hu : u ∈ ns) :
    left ≤ fanPortFor p x v es left w sep k u ns j prev ∧
      fanPortFor p x v es left w sep k u ns j prev ≤ left + w := by
  induction ns generalizing j prev with
  | nil => simp at hu
  | cons a as ih =>
    have hjk' : j + as.length + 1 ≤ k := by
      simpa [Nat.add_assoc] using hjk
    by_cases hau : a = u
    · subst hau
      simp only [fanPortFor, ite_true]
      exact fanStep_bounds hw (by omega)
    · have huas : u ∈ as := by
        rcases List.mem_cons.mp hu with h | h
        · exact absurd h.symm hau
        · exact h
      simp only [fanPortFor, hau, ite_false]
      exact ih (j := j + 1)
        (prev := fanStep left w sep k j prev (faceCandidate? p x v a es)) (by omega) huas

private theorem fanGetD_mem {α : Type} {l : List α} {i : Nat} {d : α}
    (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

private theorem nodup_eraseDups_aux {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Nodup := by
  have key : ∀ n : Nat, ∀ l : List α, l.length = n → l.eraseDups.Nodup := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l hl
      induction l with
      | nil => exact List.nodup_nil
      | cons a as =>
        rw [List.eraseDups_cons, List.nodup_cons]
        have hlen : (List.filter (fun b => !b == a) as).length < n := by
          have h1 := List.length_filter_le (fun b => !b == a) as
          have h2 : as.length + 1 = n := by
            have := hl; simp at this; omega
          omega
        refine ⟨?_, ih _ hlen _ rfl⟩
        intro hmem
        rw [List.mem_eraseDups, List.mem_filter] at hmem
        simp at hmem
  exact key l.length l rfl

private theorem portNeighbours_nodup (p : Proper) (x : List Int) (v : Nat) (es : List Nat) :
    (portNeighbours p x v es).Nodup := by
  unfold portNeighbours
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_eraseDups_aux _)

theorem fanPortFor_candidate {p : Proper} {x : List Int} {v : Nat} {es : List Nat}
    {left w sep : Int} {k u : Nat} {ns : List Nat} {j : Nat} {prev : Int}
    (hnd : ns.Nodup) (hu : u ∈ ns) :
    fanPortFor p x v es left w sep k u ns j prev =
        left + Int.fdiv ((((j + ns.idxOf u : Nat) : Int) + 1) * w) ((k : Int) + 1) ∨
      ∃ c pc, faceCandidate? p x v u es = some c ∧
        fanPortFor p x v es left w sep k u ns j prev = c ∧
        left + max 1 (Int.fdiv w 8) ≤ c ∧ c ≤ left + w - max 1 (Int.fdiv w 8) ∧
        ((j + ns.idxOf u = 0) ∨ sep ≤ c - pc) ∧
        (ns.idxOf u = 0 → pc = prev) ∧
        (ns.idxOf u ≠ 0 → pc = fanPortFor p x v es left w sep k
          (ns.getD (ns.idxOf u - 1) u) ns j prev) ∧
        (k ≤ (j + ns.idxOf u) + 1 ∨
          sep ≤ left + Int.fdiv ((((j + ns.idxOf u : Nat) : Int) + 2) * w) ((k : Int) + 1) - c) := by
  induction ns generalizing j prev with
  | nil => simp at hu
  | cons a as ih =>
    have hnd' := List.nodup_cons.mp hnd
    by_cases hau : a = u
    · subst hau
      have hstep : fanPortFor p x v es left w sep k a (a :: as) j prev =
          fanStep left w sep k j prev (faceCandidate? p x v a es) := by
        simp only [fanPortFor, ite_true]
      simp only [List.idxOf_cons_self, Nat.add_zero]
      by_cases hdef : fanStep left w sep k j prev (faceCandidate? p x v a es) =
          left + Int.fdiv (((j : Int) + 1) * w) ((k : Int) + 1)
      · exact Or.inl (by rw [hstep]; exact hdef)
      · obtain ⟨hcand, h1, h2, h3, h4⟩ := fanStep_candidate rfl hdef
        refine Or.inr ⟨fanStep left w sep k j prev (faceCandidate? p x v a es), prev,
          hcand, hstep, h1, h2, h3, ?_, ?_, h4⟩
        · intro _
          rfl
        · intro hne
          exact absurd rfl hne
    · have huas : u ∈ as := by
        rcases List.mem_cons.mp hu with h | h
        · exact absurd h.symm hau
        · exact h
      have hna : a ∉ as := hnd'.1
      have hndas : as.Nodup := hnd'.2
      have hpos : j + (a :: as).idxOf u = (j + 1) + as.idxOf u := by
        rw [DfsProof.idxOf_cons_ne hau]
        omega
      have hne : (a :: as).idxOf u ≠ 0 := by
        rw [DfsProof.idxOf_cons_ne hau]
        exact Nat.succ_ne_zero _
      rcases ih (j := j + 1)
          (prev := fanStep left w sep k j prev (faceCandidate? p x v a es)) hndas huas with
        hdef | ⟨c, pc, hcand, hres, h1, h2, hprev, htie0, htie1, hnext⟩
      · simp only [fanPortFor, hau, ite_false]
        rw [hpos]
        exact Or.inl hdef
      · refine Or.inr ⟨c, pc, hcand, ?_, h1, h2, ?_, ?_, ?_, ?_⟩
        · simp only [fanPortFor, hau, ite_false]
          exact hres
        · rw [hpos]
          exact hprev
        · intro hzero
          exact absurd hzero hne
        · intro _
          by_cases hidx0 : as.idxOf u = 0
          · rw [htie0 hidx0]
            have htarget : (a :: as).getD ((a :: as).idxOf u - 1) u = a := by
              simp [DfsProof.idxOf_cons_ne hau, hidx0]
            rw [htarget]
            simp only [fanPortFor, ite_true]
          · have hmem : as.getD (as.idxOf u - 1) u ∈ as :=
              fanGetD_mem (by
                have hlt := List.idxOf_lt_length_of_mem huas
                omega)
            have hane : a ≠ as.getD (as.idxOf u - 1) u := by
              intro heq
              rw [← heq] at hmem
              exact hna hmem
            have htarget : (a :: as).getD ((a :: as).idxOf u - 1) u =
                as.getD (as.idxOf u - 1) u := by
              obtain ⟨t, ht⟩ : ∃ t, as.idxOf u = t + 1 := ⟨as.idxOf u - 1, by omega⟩
              rw [DfsProof.idxOf_cons_ne hau, ht, Nat.add_sub_cancel, Nat.add_sub_cancel,
                List.getD_cons_succ]
            rw [htarget, htie1 hidx0]
            simp only [fanPortFor, hane, ite_false]
        · rw [hpos]
          exact hnext

theorem portCoord_aligns_sole_label {p : Proper} {x : List Int} {v u : Nat} {es : List Nat}
    (hns : portNeighbours p x v es = [u])
    (hv : (p.nodes[v]?.map (·.label)).getD false = false)
    (hd : (p.nodes[v]?.map (·.dummy)).getD true = false)
    (hf : frameKind p v = 0)
    (hc : (p.nodes[v]?.map (·.node.centerPort)).getD false = false)
    (hh : 0 < nodeH p v) (hu : (p.nodes[u]?.map (·.label)).getD false = true)
    (hfit : leftOf p x v + max 1 (Int.fdiv (nodeW p v) 8) ≤ leftOf p x u ∧
      leftOf p x u ≤ leftOf p x v + nodeW p v - max 1 (Int.fdiv (nodeW p v) 8))
    (i : Nat) (us : List Nat) (j : Nat) :
    portCoord p x v es i = leftOf p x u ∧ portCoord p x u us j = leftOf p x u := by
  unfold leftOf at hfit
  simp [portCoord, hns, hv, soleLabelPort?, hu, hd, hf, hc, hh, leftOf, hfit.1, hfit.2]

private theorem otherEnd_mem_portNeighbours (p : Proper) (x : List Int) (v : Nat)
    {es : List Nat} {i : Nat} (hi : i ∈ es) :
    otherEnd (edgeAt p i) v ∈ portNeighbours p x v es := by
  unfold portNeighbours
  rw [List.mem_mergeSort, List.mem_eraseDups]
  exact List.mem_map.mpr ⟨i, hi, rfl⟩

theorem portCoord_centers_sole_neighbour {p : Proper} {x : List Int} {v u : Nat}
    {es : List Nat} {i : Nat} (hi : i ∈ es) (hns : portNeighbours p x v es = [u])
    (hv : (p.nodes[v]?.map (·.label)).getD false = false)
    (hc : (p.nodes[v]?.map (·.node.centerPort)).getD false = true) :
    portCoord p x v es i = xAt x v := by
  have hmem := otherEnd_mem_portNeighbours p x v hi
  rw [hns, List.mem_singleton] at hmem
  have hoff (left w : Int) : soleLabelPort? p x v [u] left w = none := by
    simp [soleLabelPort?, hc]
  have hfan : fanEligible p v [u] = false := by simp [fanEligible]
  simp only [portCoord, hv, Bool.false_eq_true, ↓reduceIte, hns, hoff, hfan, Bool.false_and, hmem, List.idxOf_cons_self]
  change xAt x v - Int.fdiv (nodeW p v) 2 + Int.fdiv (1 * nodeW p v) 2 = xAt x v
  rw [Int.one_mul]
  omega

theorem portCoord_paired_fallback {p : Proper} {x : List Int} {v i : Nat} {es : List Nat}
    (hv : (p.nodes[v]?.map (·.label)).getD false = false)
    (h : pairedRails p x v es (portNeighbours p x v es) = false) :
    let ns := portNeighbours p x v es
    let j := ns.idxOf (otherEnd (edgeAt p i) v)
    portCoord p x v es i = leftOf p x v +
      Int.fdiv (((j : Int) + 1) * nodeW p v) ((ns.length : Int) + 1) := by
  have noSingle (left w : Int) :
      soleLabelPort? p x v (portNeighbours p x v es) left w = none := by
    unfold soleLabelPort?
    split
    · next heq => rw [heq] at h; simp [pairedRails] at h
    · rfl
  simp only [portCoord, hv, Bool.false_eq_true, ↓reduceIte, noSingle, h, Bool.and_false, leftOf]

theorem portCoord_bounds {p : Proper} {x : List Int} {v : Nat} {es : List Nat} {i : Nat}
    (hi : i ∈ es) (hw : 0 ≤ nodeW p v) :
    xAt x v - Int.fdiv (nodeW p v) 2 ≤ portCoord p x v es i ∧
      portCoord p x v es i ≤ xAt x v - Int.fdiv (nodeW p v) 2 + nodeW p v := by
  have hj := List.idxOf_lt_length_of_mem (otherEnd_mem_portNeighbours p x v hi)
  unfold portCoord
  simp only
  split
  · omega
  split
  · next anchor ha =>
    unfold soleLabelPort? at ha
    split at ha <;> try contradiction
    split at ha <;> try contradiction
    dsimp only at ha
    split at ha <;> try contradiction
    simp only [Option.some.injEq] at ha
    have := Int.le_max_left 1 (Int.fdiv (nodeW p v) 8)
    omega
  split
  · next _hfan =>
    exact fanPortFor_bounds hw (by omega) (otherEnd_mem_portNeighbours p x v hi)
  exact defaultPort_bounds hw hj

theorem portCoord_fan_candidate_bounds {p : Proper} {x : List Int} {v : Nat}
    {es : List Nat} {i : Nat} (hi : i ∈ es)
    (hfan : fanEligible p v (portNeighbours p x v es) = true)
    (hlabel : (p.nodes[v]?.map (·.label)).getD false = false)
    (hsole : soleLabelPort? p x v (portNeighbours p x v es)
      (xAt x v - Int.fdiv (nodeW p v) 2) (nodeW p v) = none) :
    portCoord p x v es i =
        (xAt x v - Int.fdiv (nodeW p v) 2) +
          Int.fdiv (((((portNeighbours p x v es).idxOf (otherEnd (edgeAt p i) v) : Nat) : Int) + 1) *
            nodeW p v) (((portNeighbours p x v es).length : Int) + 1) ∨
      ∃ c pc, faceCandidate? p x v (otherEnd (edgeAt p i) v) es = some c ∧
        portCoord p x v es i = c ∧
        (xAt x v - Int.fdiv (nodeW p v) 2) + max 1 (Int.fdiv (nodeW p v) 8) ≤ c ∧
        c ≤ (xAt x v - Int.fdiv (nodeW p v) 2) + nodeW p v - max 1 (Int.fdiv (nodeW p v) 8) ∧
        (((portNeighbours p x v es).idxOf (otherEnd (edgeAt p i) v) = 0) ∨
          fanSep p v ≤ c - pc) ∧
        ((portNeighbours p x v es).idxOf (otherEnd (edgeAt p i) v) ≠ 0 →
          ∃ iprev ∈ es, otherEnd (edgeAt p iprev) v =
              (portNeighbours p x v es).getD
                (((portNeighbours p x v es).idxOf (otherEnd (edgeAt p i) v)) - 1)
                (otherEnd (edgeAt p i) v) ∧
            pc = portCoord p x v es iprev) ∧
        ((portNeighbours p x v es).length ≤
            (portNeighbours p x v es).idxOf (otherEnd (edgeAt p i) v) + 1 ∨
          fanSep p v ≤
            (xAt x v - Int.fdiv (nodeW p v) 2) +
              Int.fdiv (((((portNeighbours p x v es).idxOf (otherEnd (edgeAt p i) v) : Nat) : Int) + 2) *
                nodeW p v) (((portNeighbours p x v es).length : Int) + 1) - c) := by
  unfold portCoord
  simp only [hlabel, Bool.false_eq_true, ↓reduceIte, hfan, Bool.true_and]
  rw [hsole]
  dsimp only
  split
  · next _hfan =>
    have hspec := fanPortFor_candidate (p := p) (x := x) (v := v) (es := es)
      (left := xAt x v - Int.fdiv (nodeW p v) 2) (w := nodeW p v) (sep := fanSep p v)
      (k := (portNeighbours p x v es).length) (u := otherEnd (edgeAt p i) v)
      (ns := portNeighbours p x v es) (j := 0)
      (prev := xAt x v - Int.fdiv (nodeW p v) 2)
      (portNeighbours_nodup p x v es) (otherEnd_mem_portNeighbours p x v hi)
    rcases hspec with hdef | ⟨c, pc, hcand, hres, h1, h2, hprev, -, htie1, hnext⟩
    · exact Or.inl (by simpa using hdef)
    · refine Or.inr ⟨c, pc, hcand, hres, h1, h2, ?_, ?_, ?_⟩
      · simpa using hprev
      · intro hidxne
        have hmem_u := otherEnd_mem_portNeighbours p x v hi
        have hlt := List.idxOf_lt_length_of_mem hmem_u
        have hmem_prev : (portNeighbours p x v es).getD
            (((portNeighbours p x v es).idxOf (otherEnd (edgeAt p i) v)) - 1)
            (otherEnd (edgeAt p i) v) ∈ portNeighbours p x v es :=
          fanGetD_mem (by omega)
        unfold portNeighbours at hmem_prev
        rw [List.mem_mergeSort, List.mem_eraseDups] at hmem_prev
        obtain ⟨iprev, hiprev, hip⟩ := List.mem_map.mp hmem_prev
        exact ⟨iprev, hiprev, hip, by rw [htie1 hidxne, hip]; rfl⟩
      · simpa using hnext
  · next hnot =>
    exact Or.inl rfl

theorem sourcePort_congr {p : Proper} {x : List Int} {i i' : Nat}
    (ht : (edgeAt p i).tail = (edgeAt p i').tail) (hh : (edgeAt p i).head = (edgeAt p i').head) :
    sourcePort p x i = sourcePort p x i' := by
  unfold sourcePort portAt portCoord otherEnd
  simp only [ht, hh]

theorem targetPort_congr {p : Proper} {x : List Int} {i i' : Nat}
    (ht : (edgeAt p i).tail = (edgeAt p i').tail) (hh : (edgeAt p i).head = (edgeAt p i').head) :
    targetPort p x i = targetPort p x i' := by
  unfold targetPort portAt portCoord otherEnd
  simp only [ht, hh]

theorem mem_outgoingOf {p : Proper} {i : Nat} (hi : i < p.edges.length) :
    i ∈ outgoingOf p (edgeAt p i).tail := by
  simp [outgoingOf, hi]

theorem mem_incomingOf {p : Proper} {i : Nat} (hi : i < p.edges.length) :
    i ∈ incomingOf p (edgeAt p i).head := by
  simp [incomingOf, hi]

theorem port_ranges {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (h : route p layers x = .ok r) {i : Nat} (hi : i < p.edges.length) :
    xAt x (edgeAt p i).tail - Int.fdiv (nodeW p (edgeAt p i).tail) 2 ≤ r.sourceX.getD i 0 ∧
      r.sourceX.getD i 0 ≤ xAt x (edgeAt p i).tail - Int.fdiv (nodeW p (edgeAt p i).tail) 2 +
        nodeW p (edgeAt p i).tail ∧
    xAt x (edgeAt p i).head - Int.fdiv (nodeW p (edgeAt p i).head) 2 ≤ r.targetX.getD i 0 ∧
      r.targetX.getD i 0 ≤ xAt x (edgeAt p i).head - Int.fdiv (nodeW p (edgeAt p i).head) 2 +
        nodeW p (edgeAt p i).head := by
  obtain ⟨hl, _, _, _, hp, _⟩ := route_spec h
  obtain ⟨_, hsz, _, _, hedge⟩ := layersOk_spec hl
  obtain ⟨h1, h2, _⟩ := hedge i hi
  have hs := portAt_eq (hp i hi).1
  have ht := portAt_eq (hp i hi).2
  have b1 := portCoord_bounds (x := x) (mem_outgoingOf hi) (hsz _ h1).1
  have b2 := portCoord_bounds (x := x) (mem_incomingOf hi) (hsz _ h2).1
  rw [hs]
  rw [ht]
  exact ⟨b1.1, b1.2, b2.1, b2.2⟩

theorem getD_map_range {α : Type} (f : Nat → α) (n i : Nat) (hi : i < n) (d : α) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

def KeyConst (p : Proper) (f : List Int) : Prop :=
  ∀ i a, i < p.edges.length → a < p.edges.length →
    (edgeAt p a).tail = (edgeAt p i).tail → (edgeAt p a).head = (edgeAt p i).head →
      f.getD a 0 = f.getD i 0

theorem buildSegment_ports {p : Proper} {sx tx : List Int}
    (hs : KeyConst p sx) (ht : KeyConst p tx)
    {i : Nat} (hi : i < p.edges.length) :
    (buildSegment p sx tx (gapOf p i) (segKey p i)).sourceX = sx.getD i 0 ∧
    (buildSegment p sx tx (gapOf p i) (segKey p i)).targetX = tx.getD i 0 := by
  have hes : i ∈ (gapEdges p (gapOf p i)).filter (fun i' => segKey p i' == segKey p i) := by
    simp [gapEdges, hi]
  unfold buildSegment
  simp only
  generalize hE : (gapEdges p (gapOf p i)).filter (fun i' => segKey p i' == segKey p i) = es
    at hes ⊢
  cases es with
  | nil => simp at hes
  | cons a es' =>
    have ha : a ∈ (gapEdges p (gapOf p i)).filter (fun i' => segKey p i' == segKey p i) := by
      rw [hE]; simp
    obtain ⟨hga, hka⟩ := List.mem_filter.mp ha
    have ham : a < p.edges.length := by
      simp only [gapEdges, List.mem_filter, List.mem_range] at hga
      exact hga.1
    have hk : segKey p a = segKey p i := by simpa using hka
    have hk1 : (edgeAt p a).tail = (edgeAt p i).tail := by
      have := congrArg Prod.fst hk
      simpa [segKey] using this
    have hk2 : (edgeAt p a).head = (edgeAt p i).head := by
      have := congrArg Prod.snd hk
      simpa [segKey] using this
    simp only [List.headD_cons]
    exact ⟨hs i a hi ham hk1 hk2, ht i a hi ham hk1 hk2⟩

theorem route_keyConst {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (h : route p layers x = .ok r) :
    KeyConst p r.sourceX ∧ KeyConst p r.targetX ∧ KeyConst p r.sourceRun := by
  obtain ⟨_, _, _, _, hp, _⟩ := route_spec h
  obtain ⟨_, hrun⟩ := route_run_spec h
  have hs : KeyConst p r.sourceX := by
    intro i a hi ha ht hh
    have e : sourcePort p x a = sourcePort p x i := sourcePort_congr ht hh
    rw [(hp a ha).1, (hp i hi).1] at e
    simpa only [Except.ok.injEq] using e
  have htg : KeyConst p r.targetX := by
    intro i a hi ha ht hh
    have e : targetPort p x a = targetPort p x i := targetPort_congr ht hh
    rw [(hp a ha).2, (hp i hi).2] at e
    simpa only [Except.ok.injEq] using e
  refine ⟨hs, htg, ?_⟩
  intro i a hi ha ht hh
  rw [hrun a ha, hrun i hi]
  unfold runCoord
  rw [ht]
  split
  · rfl
  · exact hs i a hi ha ht hh

theorem route_segment_facts {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (h : route p layers x = .ok r) {i : Nat} (hi : i < p.edges.length) :
    gapOf p i + 1 < layers.length ∧
    0 ≤ (r.gaps.getD (gapOf p i) default).slots ∧
    ((r.gaps.getD (gapOf p i) default).segments.getD (r.segment.getD i 0) default).sourceX =
      r.sourceRun.getD i 0 ∧
    ((r.gaps.getD (gapOf p i) default).segments.getD (r.segment.getD i 0) default).targetX =
      r.targetX.getD i 0 ∧
    (r.sourceRun.getD i 0 ≠ r.targetX.getD i 0 →
      0 ≤ ((r.gaps.getD (gapOf p i) default).segments.getD (r.segment.getD i 0) default).slot ∧
      ((r.gaps.getD (gapOf p i) default).segments.getD (r.segment.getD i 0) default).slot + 1 ≤
        (r.gaps.getD (gapOf p i) default).slots) := by
  obtain ⟨hl, _, _, _, hp, hgaps, hseg⟩ := route_spec h
  obtain ⟨_, _, _, hcov, hedge⟩ := layersOk_spec hl
  obtain ⟨ht1, hh1, hrk⟩ := hedge i hi
  obtain ⟨lt, hlt, _, hlt0⟩ := hcov _ ht1
  obtain ⟨lh, hlh, _, hlh0⟩ := hcov _ hh1
  have hg : gapOf p i + 1 < layers.length := by
    have : (rk p.rank (edgeAt p i).head).toNat < layers.length :=
      (List.getElem?_eq_some_iff.mp hlh).1
    have e : (rk p.rank (edgeAt p i).head).toNat = gapOf p i + 1 := by
      simp only [gapOf]; omega
    omega
  have hgap : r.gaps.getD (gapOf p i) default =
      numberGap (gapSegments p r.sourceRun r.targetX (gapOf p i)) := by
    rw [hgaps]
    exact getD_map_range _ _ _ (by omega) _
  have hsegi : r.segment.getD i 0 = (gapKeys p (gapOf p i)).idxOf (segKey p i) := by
    rw [hseg]
    exact getD_map_range _ _ _ hi _
  have hkey : segKey p i ∈ gapKeys p (gapOf p i) := by
    simp only [gapKeys, List.mem_eraseDups, List.mem_map]
    exact ⟨i, by simp [gapEdges, hi], rfl⟩
  have hk : (gapKeys p (gapOf p i)).idxOf (segKey p i) < (gapKeys p (gapOf p i)).length :=
    List.idxOf_lt_length_of_mem hkey
  have hsl : (gapSegments p r.sourceRun r.targetX (gapOf p i)).length =
      (gapKeys p (gapOf p i)).length := by
    simp [gapSegments]
  have hseg' : (gapSegments p r.sourceRun r.targetX (gapOf p i)).getD
      ((gapKeys p (gapOf p i)).idxOf (segKey p i)) default =
      buildSegment p r.sourceRun r.targetX (gapOf p i) (segKey p i) := by
    have := List.getElem_idxOf hk
    simp only [gapSegments, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk, this]
    rfl
  obtain ⟨_, hkt, hkr⟩ := route_keyConst h
  obtain ⟨hs, ht⟩ := buildSegment_ports hkr hkt hi
  rw [hgap, hsegi]
  generalize hidx : (gapKeys p (gapOf p i)).idxOf (segKey p i) = idx at hk hseg' ⊢
  generalize hsegs : gapSegments p r.sourceRun r.targetX (gapOf p i) = segs at hsl hseg' ⊢
  have hidxl : idx < segs.length := by rw [hsl]; exact hk
  have hG : (numberGap segs).segments.getD idx default =
      { segs.getD idx default with slot := numberSlots segs idx } := by
    simp only [numberGap]
    exact getD_map_range _ _ _ hidxl _
  have hstr : segStraight (segs.getD idx default) = false ↔
      r.sourceRun.getD i 0 ≠ r.targetX.getD i 0 := by
    rw [hseg', segStraight_false]
    simp only [hs, ht]
  rw [hG, hseg']
  refine ⟨hg, numberGap_slots_nonneg segs, hs, ht, fun hne => ?_⟩
  have hf := hstr.mpr hne
  exact ⟨(numberSlots_spec segs).2 idx hidxl hf, numberGap_slots_ge hidxl hf⟩

structure Geo where
  rk : Nat → Nat
  left : Nat → Int
  wid : Nat → Int
  yv : Nat → Int
  hv : Nat → Int
  bd : Nat → Int
  T : Nat → Int
  H : Nat → Int

def Geo.rect (G : Geo) (v : Nat) : Rect := ⟨G.left v, G.yv v, G.wid v, G.hv v⟩

structure Geo.Ok (G : Geo) (n K : Nat) : Prop where
  wid_nn : ∀ v, v < n → 0 ≤ G.wid v
  hv_nn : ∀ v, v < n → 0 ≤ G.hv v
  H_nn : ∀ k, k < K → 0 ≤ G.H k
  rk_lt : ∀ v, v < n → G.rk v < K
  band : ∀ v, v < n → G.T (G.rk v) ≤ G.yv v ∧ G.yv v + G.hv v ≤ G.T (G.rk v) + G.H (G.rk v)
  mono : ∀ k k', k < k' → k' < K → G.T k + G.H k ≤ G.T k'
  frame_flat : ∀ v, v < n → (G.bd v = -2 ∨ G.bd v = 2) → G.hv v = 0
  apart : ∀ u v, u < n → v < n → G.rk u = G.rk v → u ≠ v →
    G.bd u ≠ -2 → G.bd u ≠ 2 → G.bd v ≠ -2 → G.bd v ≠ 2 → (0 < G.hv u ∨ 0 < G.hv v) →
    G.left u + G.wid u ≤ G.left v ∨ G.left v + G.wid v ≤ G.left u
  top_at : ∀ t, t < n → G.bd t = -2 → G.yv t + G.hv t ≤ G.T (G.rk t)
  top_clear : ∀ t v, t < n → v < n → G.bd t = -2 → G.rk v = G.rk t → v ≠ t →
    G.bd v ≠ -2 → G.bd v ≠ 2 → 0 < G.hv v →
    G.left v + G.wid v ≤ G.left t ∨ G.left t ≤ G.left v
  bottom_clear : ∀ t v, t < n → v < n → G.bd t = 2 → G.rk v = G.rk t → v ≠ t →
    G.bd v ≠ -2 → G.bd v ≠ 2 → 0 < G.hv v →
    G.left t + G.wid t ≤ G.left v ∨ G.left v + G.wid v ≤ G.left t

theorem Geo.Ok.nonframe {G : Geo} {n K : Nat} (hG : G.Ok n K) {v : Nat} (hv : v < n)
    (hpos : 0 < G.hv v) : G.bd v ≠ -2 ∧ G.bd v ≠ 2 := by
  constructor <;> intro h <;> have := hG.frame_flat v hv (by omega) <;> omega

theorem Geo.Ok.range_apart {G : Geo} {n K : Nat} (hG : G.Ok n K) {u v : Nat} (hu : u < n)
    (hv : v < n) (hrk : G.rk u = G.rk v) (hne : u ≠ v) (hnt : G.bd u ≠ -2)
    (hpos : 0 < G.hv v) :
    G.left u + G.wid u ≤ G.left v ∨ G.left v + G.wid v ≤ G.left u := by
  have nf := hG.nonframe hv hpos
  by_cases hb : G.bd u = 2
  · exact hG.bottom_clear u v hu hv hb hrk.symm (Ne.symm hne) nf.1 nf.2 hpos
  · exact hG.apart u v hu hv hrk hne hnt hb nf.1 nf.2 (Or.inr hpos)

theorem Geo.Ok.top_y {G : Geo} {n K : Nat} (hG : G.Ok n K) {u v : Nat} (hu : u < n)
    (hv : v < n) (hb : G.bd u = -2) (hrk : G.rk u = G.rk v) :
    G.yv u + G.hv u ≤ G.yv v := by
  have h1 := hG.top_at u hu hb
  have h2 := (hG.band v hv).1
  rw [← hrk] at h2
  omega

theorem miss_left {P Q : Point} {R : Rect} (h : max P.x Q.x ≤ R.x) :
    Polyline.segMisses P Q R := Or.inl h

theorem miss_right {P Q : Point} {R : Rect} (h : R.x + R.w ≤ min P.x Q.x) :
    Polyline.segMisses P Q R := Or.inr (Or.inl h)

theorem miss_above {P Q : Point} {R : Rect} (h : max P.y Q.y ≤ R.y) :
    Polyline.segMisses P Q R := Or.inr (Or.inr (Or.inl h))

theorem miss_below {P Q : Point} {R : Rect} (h : R.y + R.h ≤ min P.y Q.y) :
    Polyline.segMisses P Q R := Or.inr (Or.inr (Or.inr (Or.inl h)))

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
  have hKd := hG.rk_lt d hd
  rcases Nat.lt_trichotomy (G.rk v) (G.rk d) with hlt | heq | hgt
  · have hm := hG.mono _ _ hlt hKd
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

def labelTopFree (height clearance : Int) (lines : List Int) (t : Int) : Bool :=
  lines.all fun l => decide (l < t - clearance ∨ t + height + clearance ≤ l)

private def sweepDown (height clearance u : Int) : List Int → Int
  | [] => u
  | y :: ys =>
    if u + height + clearance ≤ y then u
    else sweepDown height clearance (max u (y + clearance + 1)) ys

private def sweepUp (height clearance u : Int) : List Int → Int
  | [] => u
  | y :: ys =>
    if y < u - clearance then u
    else sweepUp height clearance (min u (y - height - clearance)) ys

def clearLabelTop (center height clearance : Int) (lines : List Int) : Int :=
  if labelTopFree height clearance lines center then center
  else
    let rows := lines.mergeSort (fun a b => decide (a ≤ b))
    let down := sweepDown height clearance center rows
    let up := sweepUp height clearance center rows.reverse
    if center - up ≤ down - center then up else down

def reversedLabelRect (slot : Int) (top heights : List Int) (r : Routing)
    (runs : List ReversedLane) (run : ReversedLane) (width height : Int) : Rect :=
  { x := run.lane + slot
    y := clearLabelTop (Int.fdiv (reverseRunMid slot top heights r run.sourceGap run.sourceSegment +
      reverseRunMid slot top heights r run.targetGap run.targetSegment) 2 - Int.fdiv height 2)
      height (Int.fdiv slot 2)
      (laneCrossings slot top heights r runs (run.lane + slot) (run.lane + slot + width))
    w := width, h := height }

private theorem sweepDown_spec (h c : Int) :
    ∀ (ys : List Int), ys.Pairwise (· ≤ ·) → ∀ (u : Int),
      let d := sweepDown h c u ys
      u ≤ d ∧ labelTopFree h c ys d = true ∧
        ∀ v, u ≤ v → labelTopFree h c ys v = true → d ≤ v
  | [], _, u => by simp [sweepDown, labelTopFree]
  | y :: ys, sorted, u => by
    obtain ⟨hy, hs⟩ := List.pairwise_cons.mp sorted
    rw [sweepDown]
    split
    · rename_i stop
      refine ⟨Int.le_refl _, ?_, fun _ hv _ => hv⟩
      simp only [labelTopFree, List.all_eq_true, decide_eq_true_eq]
      intro z hz
      right
      rcases List.mem_cons.mp hz with rfl | hz
      · exact stop
      · exact Int.le_trans stop (hy z hz)
    · obtain ⟨hd, free, least⟩ := sweepDown_spec h c ys hs (max u (y + c + 1))
      have past := Int.le_trans (Int.le_max_right _ _) hd
      simp only [labelTopFree, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at free least ⊢
      refine ⟨Int.le_trans (Int.le_max_left _ _) hd, ⟨Or.inl (by omega), free⟩, ?_⟩
      rintro v hv ⟨clear, rest⟩
      exact least v (Int.max_le.mpr ⟨hv, by omega⟩) rest

private theorem sweepUp_spec (h c : Int) :
    ∀ (ys : List Int), ys.Pairwise (fun a b => b ≤ a) → ∀ (u : Int),
      let t := sweepUp h c u ys
      t ≤ u ∧ labelTopFree h c ys t = true ∧
        ∀ v, v ≤ u → labelTopFree h c ys v = true → v ≤ t
  | [], _, u => by simp [sweepUp, labelTopFree]
  | y :: ys, sorted, u => by
    obtain ⟨hy, hs⟩ := List.pairwise_cons.mp sorted
    rw [sweepUp]
    split
    · rename_i stop
      refine ⟨Int.le_refl _, ?_, fun _ hv _ => hv⟩
      simp only [labelTopFree, List.all_eq_true, decide_eq_true_eq]
      intro z hz
      left
      rcases List.mem_cons.mp hz with rfl | hz
      · exact stop
      · exact Int.lt_of_le_of_lt (hy z hz) stop
    · obtain ⟨ht, free, greatest⟩ := sweepUp_spec h c ys hs (min u (y - h - c))
      have past := Int.le_trans ht (Int.min_le_right _ _)
      simp only [labelTopFree, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at free greatest ⊢
      refine ⟨Int.le_trans ht (Int.min_le_left _ _), ⟨Or.inr (by omega), free⟩, ?_⟩
      rintro v hv ⟨clear, rest⟩
      exact greatest v (Int.le_min.mpr ⟨hv, by omega⟩) rest

theorem clearLabelTop_nearest (center height clearance : Int) (lines : List Int) :
    let t := clearLabelTop center height clearance lines
    labelTopFree height clearance lines t = true ∧
      ∀ v, labelTopFree height clearance lines v = true →
        (t - center).natAbs < (v - center).natAbs ∨
          ((t - center).natAbs = (v - center).natAbs ∧ t ≤ v) := by
  dsimp only [clearLabelTop]
  split
  · rename_i free
    exact ⟨free, fun v _ => by omega⟩
  · have sorted : (lines.mergeSort (fun a b => decide (a ≤ b))).Pairwise (· ≤ ·) := by
      apply List.Pairwise.imp (fun {a b} h => of_decide_eq_true h)
      exact List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
        (fun a b c hab hbc => decide_eq_true (Int.le_trans (of_decide_eq_true hab)
          (of_decide_eq_true hbc)))
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) lines
    have down := sweepDown_spec height clearance _ sorted center
    have up := sweepUp_spec height clearance _ (List.pairwise_reverse.mpr sorted) center
    simp only [labelTopFree, List.all_eq_true, decide_eq_true_eq, List.mem_reverse,
      List.mem_mergeSort] at down up ⊢
    obtain ⟨hd, downFree, least⟩ := down
    obtain ⟨hu, upFree, greatest⟩ := up
    constructor
    · split <;> assumption
    · intro v hv
      rcases Int.le_total center v with h | h
      · have := least v h hv
        split <;> omega
      · have := greatest v h hv
        split <;> omega

theorem clearLabelTop_free (center height clearance : Int) (lines : List Int) :
    labelTopFree height clearance lines (clearLabelTop center height clearance lines) = true :=
  (clearLabelTop_nearest center height clearance lines).1

theorem reversedLabelRect_clear (slot : Int) (top heights : List Int) (r : Routing)
    (runs : List ReversedLane) (run : ReversedLane) (width height : Int) :
    labelTopFree height (Int.fdiv slot 2)
      (laneCrossings slot top heights r runs (run.lane + slot) (run.lane + slot + width))
      (reversedLabelRect slot top heights r runs run width height).y = true :=
  clearLabelTop_free _ _ _ _

def laneSegment (p : Proper) (o order : Nat) (px lane : Int) : RoutingSegment :=
  { tail := p.nodes.length + 2 * o + order, head := p.nodes.length + 2 * o + order
    decl := (edgeAt p ((edgesOf p o).headD 0)).decl
    slot := -1, sourceX := px, targetX := lane, edges := [], run := order }

def laneOriginals (p : Proper) (reversed : List Bool) : List Nat :=
  (List.range p.chains.length).filter fun o =>
    reversed.getD o false && !(edgesOf p o).isEmpty

def forwardGapSegments (p : Proper) (base : Routing) (reversed : List Bool) (gap : Nat) :
    List RoutingSegment :=
  ((gapSegments p base.sourceRun base.targetX gap).map fun s =>
    { s with
      edges := s.edges.filter fun i => !reversedEdge reversed p i
      decl := minDecl ((s.edges.filter fun i => !reversedEdge reversed p i).map fun i =>
        (edgeAt p i).decl) }).filter fun s =>
      !s.edges.isEmpty

def runGapCount (p : Proper) (originals : List Nat) (gap : Nat) : Nat :=
  originals.foldl (fun n o =>
    n + (if gapOf p ((edgesOf p o).getLast?.getD 0) = gap then 1 else 0) +
      (if gapOf p ((edgesOf p o).headD 0) = gap then 1 else 0)) 0

def makeLane (slot : Int) (p : Proper) (base : Routing) (x : List Int)
    (reversed : List Bool) (widths : List Int) (o index : Nat) : ReversedLane :=
  let originals := laneOriginals p reversed
  let maxLabel := originals.foldl (fun w o => max w (widths.getD o 0)) 0
  let es := edgesOf p o
  let first := es.headD 0
  let last := es.getLast?.getD 0
  let sg := gapOf p last
  let tg := gapOf p first
  { original := o
    lane := laneRight p x + slot + (index : Int) * (2 * slot + maxLabel)
    sourceGap := sg, targetGap := tg
    sourceSegment := (forwardGapSegments p base reversed sg).length +
      runGapCount p (originals.take index) sg
    targetSegment := (forwardGapSegments p base reversed tg).length +
      runGapCount p (originals.take index) tg + if sg = tg then 1 else 0
    sourceX := base.targetX.getD last 0, targetX := base.sourceX.getD first 0
    targetRun := base.sourceRun.getD first 0
    sourceNode := (edgeAt p last).head, targetNode := (edgeAt p first).tail }

def plannedLanes (slot : Int) (p : Proper) (base : Routing) (x : List Int)
    (reversed : List Bool) (widths : List Int) : List ReversedLane :=
  (laneOriginals p reversed).zipIdx.map fun q => makeLane slot p base x reversed widths q.1 q.2

def laneGapSegments (p : Proper) (base : Routing) (reversed : List Bool)
    (runs : List ReversedLane) (gap : Nat) : List RoutingSegment :=
  forwardGapSegments p base reversed gap ++ runs.flatMap fun run =>
    (if run.sourceGap = gap then [laneSegment p run.original 0 run.sourceX run.lane] else []) ++
    (if run.targetGap = gap then [laneSegment p run.original 1 run.targetRun run.lane] else [])

def columnCycle (segs : List RoutingSegment) (k : Nat) : Bool :=
  (List.range segs.length).any fun j =>
    j != k && slotAbove (segs.getD k default) (segs.getD j default) &&
      slotAbove (segs.getD j default) (segs.getD k default)

def columnFree (segs : List RoutingSegment) (c : Int) : Bool :=
  segs.all fun s => s.sourceX != c && s.targetX != c

def jogNeighbour (sources : List Int) (segs : List RoutingSegment) (k : Nat) (left : Bool) :
    Int :=
  (List.range segs.length).foldl (fun n i =>
    if !(segs.getD i default).edges.isEmpty &&
        (segs.getD i default).tail == (segs.getD k default).tail &&
        (left && decide (sources.getD i 0 < sources.getD k 0) &&
            (n == sources.getD k 0 || decide (n < sources.getD i 0)) ||
          !left && decide (sources.getD k 0 < sources.getD i 0) &&
            (n == sources.getD k 0 || decide (sources.getD i 0 < n)))
    then sources.getD i 0 else n) (sources.getD k 0)

def jogAt (segs : List RoutingSegment) (own n : Int) : Option Int :=
  if Int.fdiv (own + n) 2 ≠ own ∧ Int.fdiv (own + n) 2 ≠ n ∧
      columnFree segs (Int.fdiv (own + n) 2) = true then
    some (Int.fdiv (own + n) 2)
  else none

def jogColumn (sources : List Int) (segs : List RoutingSegment) (k : Nat) : Option Int :=
  match jogAt segs (sources.getD k 0)
      (jogNeighbour sources segs k !(decide (sources.getD k 0 < (segs.getD k default).targetX))) with
  | some c => some c
  | none => jogAt segs (sources.getD k 0)
      (jogNeighbour sources segs k (decide (sources.getD k 0 < (segs.getD k default).targetX)))

def jogStep (sources : List Int) (segs : List RoutingSegment) (k : Nat) : List RoutingSegment :=
  if columnCycle segs k then
    match jogColumn sources segs k with
    | some c => segs.set k { segs.getD k default with sourceX := c }
    | none => segs
  else segs

def jogOrder (segs : List RoutingSegment) : List Nat :=
  ((List.range segs.length).filter fun k => !(segs.getD k default).edges.isEmpty).mergeSort
    fun a b => decide (segBefore segs b a)

def jogGap (segs : List RoutingSegment) : List RoutingSegment :=
  (jogOrder segs).foldl (jogStep (segs.map (·.sourceX))) segs

def segmentRun (segs : List RoutingSegment) (i : Nat) (run : Int) : Int :=
  match segs.findIdx? (fun s => s.edges.contains i) with
  | some j => (segs.getD j default).sourceX
  | none => run

def assembleLaneRouting (p : Proper) (base : Routing) (reversed : List Bool)
    (runs : List ReversedLane) : LaneRouting :=
  let raw := fun gap => jogGap (laneGapSegments p base reversed runs gap)
  { routing := { base with
      gaps := (List.range base.gaps.length).map fun gap => numberGap (raw gap)
      sourceRun := (List.range p.edges.length).map fun i =>
        segmentRun (raw (gapOf p i)) i (base.sourceRun.getD i 0)
      segment := (List.range p.edges.length).map fun i =>
        ((raw (gapOf p i)).findIdx? fun s => s.edges.contains i).getD 0 }
    runs := runs }

theorem jog_foldl {α β : Type} (P : α → Prop) (f : α → β → α) :
    ∀ (l : List β) (a : α), P a → (∀ b ∈ l, ∀ c, P c → P (f c b)) → P (l.foldl f a)
  | [], _, ha, _ => ha
  | b :: l, a, ha, hf =>
    jog_foldl P f l (f a b) (hf b (by simp) a ha) (fun b' hb' => hf b' (by simp [hb']))

theorem getD_mem_of_lt {l : List RoutingSegment} {m : Nat} (hm : m < l.length) :
    l.getD m default ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
  exact List.getElem_mem hm

theorem jogNeighbour_cases (sources : List Int) (segs : List RoutingSegment) (k : Nat)
    (left : Bool) :
    jogNeighbour sources segs k left = sources.getD k 0 ∨
      ∃ i, i < segs.length ∧ (segs.getD i default).edges ≠ [] ∧
        (segs.getD i default).tail = (segs.getD k default).tail ∧
        jogNeighbour sources segs k left = sources.getD i 0 := by
  unfold jogNeighbour
  refine jog_foldl (fun n => n = sources.getD k 0 ∨
      ∃ i, i < segs.length ∧ (segs.getD i default).edges ≠ [] ∧
        (segs.getD i default).tail = (segs.getD k default).tail ∧ n = sources.getD i 0)
    _ _ _ (Or.inl rfl) ?_
  intro i hi n hn
  split
  · next h =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      beq_iff_eq] at h
    exact Or.inr ⟨i, List.mem_range.mp hi, h.1.1, h.1.2, rfl⟩
  · exact hn

theorem jogAt_some {segs : List RoutingSegment} {own n c : Int} (h : jogAt segs own n = some c) :
    c = Int.fdiv (own + n) 2 ∧ c ≠ own ∧ c ≠ n := by
  unfold jogAt at h
  split at h
  · next hc =>
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, hc.1, hc.2.1⟩
  · cases h

theorem jogColumn_spec {sources : List Int} {segs : List RoutingSegment} {k : Nat} {c : Int}
    (h : jogColumn sources segs k = some c) :
    ∃ i, i < segs.length ∧ (segs.getD i default).edges ≠ [] ∧
      (segs.getD i default).tail = (segs.getD k default).tail ∧
      sources.getD i 0 ≠ sources.getD k 0 ∧
      c = Int.fdiv (sources.getD k 0 + sources.getD i 0) 2 := by
  have hside : ∃ left, c = Int.fdiv (sources.getD k 0 + jogNeighbour sources segs k left) 2 ∧
      c ≠ sources.getD k 0 := by
    unfold jogColumn at h
    split at h
    · next c' hc =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, (jogAt_some hc).1, (jogAt_some hc).2.1⟩
    · exact ⟨_, (jogAt_some h).1, (jogAt_some h).2.1⟩
  obtain ⟨left, hc, hown⟩ := hside
  rcases jogNeighbour_cases sources segs k left with he | ⟨i, hi, hed, ht, he⟩
  · rw [he, Int.fdiv_eq_ediv_of_nonneg _ (by decide)] at hc
    exact (hown (by omega)).elim
  · rw [he] at hc
    refine ⟨i, hi, hed, ht, fun heq => ?_, hc⟩
    rw [heq, Int.fdiv_eq_ediv_of_nonneg _ (by decide)] at hc
    exact hown (by omega)

def JogShape (segs cur : List RoutingSegment) : Prop :=
  cur.length = segs.length ∧ ∀ m, m < segs.length → ∃ c,
    cur.getD m default = { segs.getD m default with sourceX := c } ∧
    (c = (segs.getD m default).sourceX ∨
      ((segs.getD m default).edges ≠ [] ∧ ∃ i, i < segs.length ∧
        (segs.getD i default).edges ≠ [] ∧
        (segs.getD i default).tail = (segs.getD m default).tail ∧
        (segs.getD i default).sourceX ≠ (segs.getD m default).sourceX ∧
        c = Int.fdiv ((segs.getD m default).sourceX + (segs.getD i default).sourceX) 2))

theorem sources_getD {segs : List RoutingSegment} {m : Nat} (hm : m < segs.length) :
    (segs.map (·.sourceX)).getD m 0 = (segs.getD m default).sourceX := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]

theorem jogStep_shape {segs cur : List RoutingSegment} {k : Nat} (hk : k < segs.length)
    (hfw : (segs.getD k default).edges ≠ []) (h : JogShape segs cur) :
    JogShape segs (jogStep (segs.map (·.sourceX)) cur k) := by
  unfold jogStep
  split
  · split
    · next c hc =>
      obtain ⟨i, hi, hie, hit, hne, hcv⟩ := jogColumn_spec hc
      obtain ⟨hlen, hall⟩ := h
      have hi' : i < segs.length := by omega
      obtain ⟨ci, hci, _⟩ := hall i hi'
      obtain ⟨ck, hck, _⟩ := hall k hk
      simp only [hci, hck] at hie hit
      rw [sources_getD hi', sources_getD hk] at hne hcv
      refine ⟨by rw [List.length_set, hlen], fun m hm => ?_⟩
      have hkc : k < cur.length := by omega
      by_cases hkm : k = m
      · subst hkm
        refine ⟨c, ?_, Or.inr ⟨hfw, i, hi', hie, hit, hne, hcv⟩⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hkc, Option.getD_some, hck]
      · obtain ⟨cm, hcm, hprop⟩ := hall m hm
        refine ⟨cm, ?_, hprop⟩
        rw [← hcm, List.getD_eq_getElem?_getD, List.getElem?_set_ne hkm,
          ← List.getD_eq_getElem?_getD]
    · exact h
  · exact h

theorem mem_jogOrder {segs : List RoutingSegment} {k : Nat} (h : k ∈ jogOrder segs) :
    k < segs.length ∧ (segs.getD k default).edges ≠ [] := by
  unfold jogOrder at h
  rw [List.mem_mergeSort] at h
  simp only [List.mem_filter, List.mem_range, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at h
  exact h

theorem jogGap_shape (segs : List RoutingSegment) : JogShape segs (jogGap segs) := by
  unfold jogGap
  refine jog_foldl (JogShape segs) _ _ _
    ⟨rfl, fun m _ => ⟨(segs.getD m default).sourceX, rfl, Or.inl rfl⟩⟩ ?_
  intro k hk cur hcur
  obtain ⟨hkl, hfw⟩ := mem_jogOrder hk
  exact jogStep_shape hkl hfw hcur

theorem jogGap_length (segs : List RoutingSegment) : (jogGap segs).length = segs.length :=
  (jogGap_shape segs).1

theorem jogGap_getD {segs : List RoutingSegment} {m : Nat} (hm : m < segs.length) :
    ((jogGap segs).getD m default).edges = (segs.getD m default).edges ∧
    ((jogGap segs).getD m default).tail = (segs.getD m default).tail ∧
    ((jogGap segs).getD m default).targetX = (segs.getD m default).targetX ∧
    (((jogGap segs).getD m default).sourceX = (segs.getD m default).sourceX ∨
      ∃ i, i < segs.length ∧ (segs.getD i default).edges ≠ [] ∧
        (segs.getD i default).tail = (segs.getD m default).tail ∧
        (segs.getD i default).sourceX ≠ (segs.getD m default).sourceX ∧
        ((jogGap segs).getD m default).sourceX =
          Int.fdiv ((segs.getD m default).sourceX + (segs.getD i default).sourceX) 2) := by
  obtain ⟨c, hc, hcase⟩ := (jogGap_shape segs).2 m hm
  rw [hc]
  refine ⟨rfl, rfl, rfl, ?_⟩
  rcases hcase with h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr h

theorem jogGap_lane {segs : List RoutingSegment} {k : Nat} {s : RoutingSegment}
    (hk : segs[k]? = some s) (he : s.edges = []) : (jogGap segs)[k]? = some s := by
  have hlt : k < segs.length := (List.getElem?_eq_some_iff.mp hk).1
  have hd : segs.getD k default = s := by simp [List.getD_eq_getElem?_getD, hk]
  obtain ⟨c, hc, hcase⟩ := (jogGap_shape segs).2 k hlt
  rw [hd] at hc hcase
  have hcs : c = s.sourceX := by
    rcases hcase with h | ⟨hne, _⟩
    · exact h
    · exact absurd he hne
  have hl : k < (jogGap segs).length := by rw [jogGap_length]; exact hlt
  have hg : (jogGap segs)[k]? = some ((jogGap segs).getD k default) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  rw [hg, hc, hcs]

theorem lane_run_eq {p : Proper} {base : Routing} {reversed : List Bool}
    {runs : List ReversedLane} {i j : Nat} (hi : i < p.edges.length)
    (hf : (jogGap (laneGapSegments p base reversed runs (gapOf p i))).findIdx?
      (fun s => s.edges.contains i) = some j) :
    runOf (assembleLaneRouting p base reversed runs).routing i =
      ((jogGap (laneGapSegments p base reversed runs (gapOf p i))).getD j default).sourceX := by
  have h : (assembleLaneRouting p base reversed runs).routing.sourceRun.getD i 0 =
      segmentRun (jogGap (laneGapSegments p base reversed runs (gapOf p i))) i
        (base.sourceRun.getD i 0) :=
    getD_map_range _ _ _ hi _
  unfold runOf
  rw [h]
  simp only [segmentRun, hf]

def routeWithLanes (slot : Int) (p : Proper) (layers : List (List Nat)) (x : List Int)
    (reversed : List Bool) (labelWidths : List Int) : Except LayoutError LaneRouting :=
  if slot < 1 then .error .domain
  else match route p layers x with
  | .error e => .error e
  | .ok base =>
    let runs := plannedLanes slot p base x reversed labelWidths
    if runs.all (fun run => decide (I32_MIN ≤ run.lane ∧ run.lane ≤ I32_MAX)) then
      .ok (assembleLaneRouting p base reversed runs)
    else .error .overflow

theorem routeWithLanes_spec {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x : List Int} {reversed : List Bool} {widths : List Int} {lr : LaneRouting}
    (h : routeWithLanes slot p layers x reversed widths = .ok lr) :
    ∃ base, route p layers x = .ok base ∧ 1 ≤ slot ∧
      lr = assembleLaneRouting p base reversed (plannedLanes slot p base x reversed widths) := by
  unfold routeWithLanes at h
  split at h
  · simp at h
  · next hs =>
    split at h
    · simp at h
    · next base hb =>
      dsimp only at h
      split at h
      · simp only [Except.ok.injEq] at h
        exact ⟨base, hb, by omega, h.symm⟩
      · simp at h

theorem routeWithLanes_geometry {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x : List Int} {reversed : List Bool} {widths : List Int} {lr : LaneRouting}
    (h : routeWithLanes slot p layers x reversed widths = .ok lr) :
    layersOk p layers = true ∧ x.length = p.nodes.length ∧
      lr.routing.sourceX.length = p.edges.length ∧
      lr.routing.targetX.length = p.edges.length ∧
      lr.routing.gaps.length = layers.length - 1 ∧
      (∀ i, i < p.edges.length →
        sourcePort p x i = .ok (lr.routing.sourceX.getD i 0) ∧
        targetPort p x i = .ok (lr.routing.targetX.getD i 0)) ∧
      ∀ g ∈ lr.routing.gaps, ∃ segs, g = numberGap segs := by
  obtain ⟨base, hb, _, rfl⟩ := routeWithLanes_spec h
  obtain ⟨hl, hx, hs, ht, hp, hg, _⟩ := route_spec hb
  refine ⟨hl, hx, hs, ht, ?_, hp, ?_⟩
  · simp only [assembleLaneRouting, List.length_map, List.length_range]
    rw [hg]
    simp
  · intro g hm
    simp only [assembleLaneRouting, List.mem_map, List.mem_range] at hm
    obtain ⟨k, _, rfl⟩ := hm
    exact ⟨_, rfl⟩

theorem routeWithLanes_gap_nonneg {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x : List Int} {reversed : List Bool} {widths : List Int} {lr : LaneRouting}
    (h : routeWithLanes slot p layers x reversed widths = .ok lr) :
    ∀ k, k + 1 < layers.length → 0 ≤ (lr.routing.gaps.getD k default).slots := by
  obtain ⟨_, _, _, _, hlen, _, hg⟩ := routeWithLanes_geometry h
  intro k hk
  have hkl : k < lr.routing.gaps.length := by omega
  have heq : lr.routing.gaps.getD k default = lr.routing.gaps[k] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some]
  rw [heq]
  obtain ⟨segs, hs⟩ := hg _ (List.getElem_mem hkl)
  rw [hs]
  exact numberGap_slots_nonneg segs

theorem geo_ok_withLanes {slot gap : Int} {rankGap : Nat → Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {reversed : List Bool} {widths : List Int} {lr : LaneRouting}
    (h : routeWithLanes slot p layers x reversed widths = .ok lr)
    (hF : CoordFacts p layers x y top lr.routing gap rankGap slot) :
    (routeGeo p layers x y top).Ok p.nodes.length layers.length :=
  geo_ok_of_layers (routeWithLanes_geometry h).1 (routeWithLanes_gap_nonneg h) hF

theorem reverseRunMid_bounds {slot rankGap : Int} {top heights : List Int} {r : Routing}
    {gap index : Nat} (hslot : 1 ≤ slot) (hhalf : Int.fdiv slot 2 ≤ rankGap)
    (hsl : 0 ≤ ((r.gaps.getD gap default).segments.getD index default).slot)
    (hcount : ((r.gaps.getD gap default).segments.getD index default).slot + 1 ≤
      (r.gaps.getD gap default).slots)
    (hstep : top.getD gap 0 + heights.getD gap 0 + rankGap +
      slot * (r.gaps.getD gap default).slots ≤ top.getD (gap + 1) 0) :
    top.getD gap 0 + heights.getD gap 0 ≤ reverseRunMid slot top heights r gap index ∧
      reverseRunMid slot top heights r gap index ≤ top.getD (gap + 1) 0 := by
  have hhalf0 := Int.fdiv_nonneg (by omega : 0 ≤ slot) (by decide : 0 ≤ (2 : Int))
  have hmul0 := Int.mul_nonneg (by omega : 0 ≤ slot) (by omega :
    0 ≤ ((r.gaps.getD gap default).segments.getD index default).slot + 1)
  have hmul := Int.mul_le_mul_of_nonneg_left hcount (by omega : 0 ≤ slot)
  unfold reverseRunMid
  omega

theorem laneSlots_separate_overlapping_segments {slot : Int} {p : Proper}
    {layers : List (List Nat)} {x : List Int} {reversed : List Bool} {widths : List Int}
    {lr : LaneRouting} (h : routeWithLanes slot p layers x reversed widths = .ok lr) :
    ∀ g ∈ lr.routing.gaps, ∀ s ∈ g.segments, ∀ t ∈ g.segments,
      s ≠ t → segConflict s t = true → s.slot ≠ t.slot := by
  intro g hg s hs t ht hne hc
  obtain ⟨_, _, _, _, _, _, hgap⟩ := routeWithLanes_geometry h
  obtain ⟨segs, rfl⟩ := hgap g hg
  simp only [numberGap, List.mem_map, List.mem_range] at hs ht
  obtain ⟨i, hi, rfl⟩ := hs
  obtain ⟨j, hj, rfl⟩ := ht
  have hij : i ≠ j := by intro heq; subst heq; exact hne rfl
  exact numberGap_separates segs hi hj hij hc

theorem laneRight_bound (p : Proper) (x : List Int) {v : Nat} (hv : v < p.nodes.length) :
    xAt x v - Int.fdiv (nodeW p v) 2 + nodeW p v +
      (p.nodes.getD v default).node.loopExtent ≤ laneRight p x := by
  have h := foldl_cmax_ge_mem
    (fun v => xAt x v - Int.fdiv (nodeW p v) 2 + nodeW p v +
      (p.nodes.getD v default).node.loopExtent)
    (fun _ => true) (List.range p.nodes.length) 0 v (List.mem_range.mpr hv) rfl
  simpa only [laneRight, ite_true] using h

theorem plannedLanes_mem {slot : Int} {p : Proper} {base : Routing} {x : List Int}
    {reversed : List Bool} {widths : List Int} {run : ReversedLane}
    (h : run ∈ plannedLanes slot p base x reversed widths) :
    ∃ o index, (o, index) ∈ (laneOriginals p reversed).zipIdx ∧
      run = makeLane slot p base x reversed widths o index := by
  simp only [plannedLanes, List.mem_map] at h
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q.1, q.2, hq, rfl⟩

def reversedPoints (slot : Int) (p : Proper) (y top heights : List Int)
    (r : Routing) (run : ReversedLane) : List Point :=
  let cs := reverseRunMid slot top heights r run.sourceGap run.sourceSegment
  let ct := reverseRunMid slot top heights r run.targetGap run.targetSegment
  let targetY := tailPortY p y run.targetNode
  [⟨run.sourceX, yAt y run.sourceNode⟩, ⟨run.sourceX, cs⟩,
    ⟨run.lane, cs⟩, ⟨run.lane, ct⟩, ⟨run.targetRun, ct⟩,
    ⟨run.targetRun, targetY⟩, ⟨run.targetX, targetY⟩]

def laneRouteOf (slot : Int) (p : Proper) (y top heights : List Int)
    (r : LaneRouting) (o : Nat) : Except LayoutError EdgeRoute :=
  match r.runs.find? (fun run => run.original == o) with
  | none => routeOf p slot y top heights r.routing o
  | some run =>
    let points := reversedPoints slot p y top heights r.routing run
    if points.all (fun q => decide (I32_MIN ≤ q.x ∧ q.x ≤ I32_MAX ∧
        I32_MIN ≤ q.y ∧ q.y ≤ I32_MAX)) then .ok ⟨o, dedup points⟩
    else .error .overflow

def routePointsWithLanes (slot : Int) (p : Proper) (layers : List (List Nat))
    (x y top : List Int) (r : LaneRouting) : Except LayoutError (List EdgeRoute) :=
  if !layersOk p layers ∨ x.length ≠ p.nodes.length ∨ y.length ≠ p.nodes.length ∨
      top.length ≠ layers.length ∨ slot < 1 then .error .domain
  else mapOk (laneRouteOf slot p y top (layers.map (layerHeight p)) r)
    (List.range p.chains.length)

theorem laneRouteOf_original {slot : Int} {p : Proper} {y top heights : List Int}
    {r : LaneRouting} {o : Nat} {rt : EdgeRoute}
    (h : laneRouteOf slot p y top heights r o = .ok rt) : rt.original = o := by
  unfold laneRouteOf at h
  split at h
  · unfold routeOf at h
    split at h
    · simp at h
    · simp only [Except.ok.injEq] at h
      subst h; rfl
  · dsimp only at h
    split at h
    · simp only [Except.ok.injEq] at h
      subst h; rfl
    · simp at h

theorem routePointsWithLanes_mem {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {r : LaneRouting} {routes : List EdgeRoute}
    (h : routePointsWithLanes slot p layers x y top r = .ok routes)
    {rt : EdgeRoute} (hrt : rt ∈ routes) :
    rt.original < p.chains.length ∧
      laneRouteOf slot p y top (layers.map (layerHeight p)) r rt.original = .ok rt := by
  unfold routePointsWithLanes at h
  split at h
  · simp at h
  · obtain ⟨o, ho, he⟩ := mapOk_mem _ _ _ h rt hrt
    have hor := laneRouteOf_original he
    rw [hor]
    exact ⟨List.mem_range.mp ho, he⟩

theorem plannedLane_reversed {slot : Int} {p : Proper} {base : Routing} {x : List Int}
    {reversed : List Bool} {widths : List Int} {run : ReversedLane}
    (h : run ∈ plannedLanes slot p base x reversed widths) :
    reversed.getD run.original false = true := by
  obtain ⟨o, index, hq, rfl⟩ := plannedLanes_mem h
  have hm : o ∈ laneOriginals p reversed := by
    rw [← List.zipIdx_map_fst 0 (laneOriginals p reversed)]
    exact List.mem_map.mpr ⟨(o, index), hq, rfl⟩
  simp only [laneOriginals, List.mem_filter, Bool.and_eq_true] at hm
  exact hm.2.1

theorem plannedLane_exists {slot : Int} {p : Proper} {base : Routing} {x : List Int}
    {reversed : List Bool} {widths : List Int} {o : Nat}
    (ho : o < p.chains.length) (hr : reversed.getD o false = true)
    (hne : (edgesOf p o).isEmpty = false) :
    ∃ run ∈ plannedLanes slot p base x reversed widths, run.original = o := by
  have hm : o ∈ laneOriginals p reversed := by
    simp only [laneOriginals, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true']
    exact ⟨ho, hr, hne⟩
  rw [← List.zipIdx_map_fst 0 (laneOriginals p reversed)] at hm
  obtain ⟨q, hq, hqo⟩ := List.mem_map.mp hm
  refine ⟨makeLane slot p base x reversed widths q.1 q.2, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨q, hq, rfl⟩
  · exact hqo

theorem plannedLane_endpoints {slot : Int} {p : Proper} {base : Routing} {x : List Int}
    {reversed : List Bool} {widths : List Int} {run : ReversedLane} {i₀ i₁ : Nat}
    (hm : run ∈ plannedLanes slot p base x reversed widths)
    (h0 : (edgesOf p run.original).head? = some i₀)
    (h1 : (edgesOf p run.original).getLast? = some i₁) :
    run.sourceX = base.targetX.getD i₁ 0 ∧
      run.targetX = base.sourceX.getD i₀ 0 ∧
      run.sourceNode = (edgeAt p i₁).head ∧ run.targetNode = (edgeAt p i₀).tail ∧
      run.sourceGap = gapOf p i₁ ∧ run.targetGap = gapOf p i₀ ∧
      run.targetRun = base.sourceRun.getD i₀ 0 := by
  obtain ⟨o, index, _, rfl⟩ := plannedLanes_mem hm
  have hh : (edgesOf p o).headD 0 = i₀ := by
    cases he : edgesOf p o with
    | nil => simp [he, makeLane] at h0
    | cons a as =>
      simp only [makeLane, he, List.head?_cons, Option.some.injEq] at h0
      simpa [List.headD, he] using h0
  have hl : ((edgesOf p o).getLast?).getD 0 = i₁ := by
    have h1' : (edgesOf p o).getLast? = some i₁ := by simpa only [makeLane] using h1
    rw [h1']
    rfl
  simp only [makeLane, hh, hl]
  trivial

theorem reversedPoints_orthogonal (slot : Int) (p : Proper) (y top heights : List Int)
    (r : Routing) (run : ReversedLane) :
    Polyline.isOrthogonal (reversedPoints slot p y top heights r run) = true := by
  simp [reversedPoints, Polyline.isOrthogonal, Polyline.isOrthogonal_cons]

theorem reversedPoints_endpoints (slot : Int) (p : Proper) (y top heights : List Int)
    (r : Routing) (run : ReversedLane) :
    (reversedPoints slot p y top heights r run).head? =
      some ⟨run.sourceX, yAt y run.sourceNode⟩ ∧
    (reversedPoints slot p y top heights r run).getLast? =
      some ⟨run.targetX, tailPortY p y run.targetNode⟩ := by
  simp [reversedPoints]

theorem gapLine_miss {G : Geo} {n K k v : Nat} (hG : G.Ok n K)
    (hk : k + 1 < K) (hv : v < n) {c ax bx : Int}
    (hc0 : G.T k + G.H k ≤ c) (hc1 : c ≤ G.T (k + 1)) :
    Polyline.segMisses ⟨ax, c⟩ ⟨bx, c⟩ (G.rect v) := by
  have bv := hG.band v hv
  have hKv := hG.rk_lt v hv
  by_cases h : G.rk v ≤ k
  · have bound : G.yv v + G.hv v ≤ G.T k + G.H k := by
      by_cases heq : G.rk v = k
      · simpa [heq] using bv.2
      · have hm := hG.mono (G.rk v) k (by omega) (by omega)
        have hh := hG.H_nn k (by omega)
        omega
    exact miss_below (by dsimp [Geo.rect]; omega)
  · have bound : G.T (k + 1) ≤ G.yv v := by
      by_cases heq : G.rk v = k + 1
      · simpa [heq] using bv.1
      · have hm := hG.mono (k + 1) (G.rk v) (by omega) hKv
        have hh := hG.H_nn (k + 1) hk
        omega
    exact miss_above (by dsimp [Geo.rect]; omega)

theorem upperStub_miss {G : Geo} {n K k u v : Nat} (hG : G.Ok n K)
    (hu : u < n) (hv : v < n) (hne : v ≠ u) (hpos : 0 < G.hv v) (hr : G.rk u = k + 1)
    {px c : Int} (hp : G.left u ≤ px ∧ px ≤ G.left u + G.wid u)
    (hc0 : G.T k + G.H k ≤ c) (hc1 : c ≤ G.T (k + 1)) :
    Polyline.segMisses ⟨px, G.yv u⟩ ⟨px, c⟩ (G.rect v) := by
  have bu := hG.band u hu
  have bv := hG.band v hv
  have hKu := hG.rk_lt u hu
  have hKv := hG.rk_lt v hv
  have hhu := hG.hv_nn u hu
  rw [hr] at bu hKu
  rcases Nat.lt_trichotomy (G.rk v) (k + 1) with h | h | h
  · have bound : G.yv v + G.hv v ≤ c := by
      by_cases heq : G.rk v = k
      · rw [heq] at bv; omega
      · have hm := hG.mono (G.rk v) k (by omega) (by omega)
        have hh := hG.H_nn k (by omega)
        omega
    exact miss_below (by dsimp [Geo.rect]; omega)
  · by_cases hbt : G.bd u = -2
    · apply miss_above
      have hty := hG.top_y hu hv hbt (by omega)
      rw [h] at bv
      geo_omega
    · exact range_miss (hG.range_apart hu hv (by omega) (Ne.symm hne) hbt hpos) hp hp
  · have hm := hG.mono (k + 1) (G.rk v) h hKv
    exact miss_above (by dsimp [Geo.rect]; omega)

theorem lowerStub_miss {G : Geo} {n K k u v : Nat} (hG : G.Ok n K)
    (hu : u < n) (hv : v < n) (hne : v ≠ u) (hpos : 0 < G.hv v) (hr : G.rk u = k)
    (hk : k + 1 < K) {px c : Int}
    (hx : (G.bd u ≠ -2 ∧ G.left u ≤ px ∧ px ≤ G.left u + G.wid u) ∨
      (G.bd u = -2 ∧ px = G.left u))
    (hc0 : G.T k + G.H k ≤ c) (hc1 : c ≤ G.T (k + 1)) :
    Polyline.segMisses ⟨px, c⟩ ⟨px, G.yv u + G.hv u⟩ (G.rect v) := by
  have bu := hG.band u hu
  have bv := hG.band v hv
  have hKu := hG.rk_lt u hu
  have hKv := hG.rk_lt v hv
  have hhu := hG.hv_nn u hu
  rw [hr] at bu hKu
  rcases Nat.lt_trichotomy (G.rk v) k with h | h | h
  · have hm := hG.mono (G.rk v) k h hKu
    have hh := hG.H_nn k hKu
    exact miss_below (by dsimp [Geo.rect]; omega)
  · rcases hx with ⟨hnt, hp⟩ | ⟨hbt, rfl⟩
    · exact range_miss (hG.range_apart hu hv (by omega) (Ne.symm hne) hnt hpos) hp hp
    · have nf := hG.nonframe hv hpos
      rcases hG.top_clear u v hu hv hbt (by omega) hne nf.1 nf.2 hpos with h' | h'
      · apply miss_right
        geo_omega
      · apply miss_left
        geo_omega
  · have bound : c ≤ G.yv v := by
      by_cases heq : G.rk v = k + 1
      · rw [heq] at bv; omega
      · have hm := hG.mono (k + 1) (G.rk v) (by omega) hKv
        have hh := hG.H_nn (k + 1) hk
        omega
    exact miss_above (by dsimp [Geo.rect]; omega)

theorem reversedSevenPoint_avoids {G : Geo} {n K source target v sg tg : Nat}
    (hG : G.Ok n K) (hs : source < n) (ht : target < n) (hv : v < n)
    (hvs : v ≠ source) (hvt : v ≠ target) (hpos : 0 < G.hv v)
    (hsr : G.rk source = sg + 1) (htr : G.rk target = tg)
    (htg : tg + 1 < K) {sx tx tr cs ct lane : Int}
    (hsx : G.left source ≤ sx ∧ sx ≤ G.left source + G.wid source)
    (htx : G.left target ≤ tx ∧ tx ≤ G.left target + G.wid target)
    (htrun : (G.bd target ≠ -2 ∧ tr = tx) ∨ (G.bd target = -2 ∧ tr = G.left target))
    (hcs0 : G.T sg + G.H sg ≤ cs) (hcs1 : cs ≤ G.T (sg + 1))
    (hct0 : G.T tg + G.H tg ≤ ct) (hct1 : ct ≤ G.T (tg + 1))
    (hlane : G.left v + G.wid v ≤ lane) :
    Polyline.allSegsMiss
      [⟨sx, G.yv source⟩, ⟨sx, cs⟩, ⟨lane, cs⟩, ⟨lane, ct⟩, ⟨tr, ct⟩,
        ⟨tr, G.yv target + G.hv target⟩, ⟨tx, G.yv target + G.hv target⟩] (G.rect v) := by
  have hw := hG.wid_nn target ht
  have htrr : G.left target ≤ tr ∧ tr ≤ G.left target + G.wid target := by
    rcases htrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact htx
    · omega
  have hxr : (G.bd target ≠ -2 ∧ G.left target ≤ tr ∧ tr ≤ G.left target + G.wid target) ∨
      (G.bd target = -2 ∧ tr = G.left target) := by
    rcases htrun with ⟨hnt, _⟩ | h
    · exact Or.inl ⟨hnt, htrr⟩
    · exact Or.inr h
  exact ⟨upperStub_miss hG hs hv hvs hpos hsr hsx hcs0 hcs1,
    gapLine_miss hG (by have := hG.rk_lt source hs; omega) hv hcs0 hcs1,
    miss_right (by dsimp [Geo.rect]; simpa using hlane),
    gapLine_miss hG htg hv hct0 hct1,
    lowerStub_miss hG ht hv hvt hpos htr htg hxr hct0 hct1,
    bottomEdge_hseg_miss hG ht hv hvt hpos htrr htx, trivial⟩

theorem laneRouteOf_forward_endpoints {slot : Int} {p : Proper} {y top heights : List Int}
    {r : LaneRouting} {o i₀ i₁ : Nat} {rt : EdgeRoute}
    (hn : r.runs.find? (fun run => run.original == o) = none)
    (h : laneRouteOf slot p y top heights r o = .ok rt)
    (h0 : (edgesOf p o).head? = some i₀) (h1 : (edgesOf p o).getLast? = some i₁) :
    rt.points.head? = some (pieceStart p y r.routing i₀) ∧
      rt.points.getLast? = some (pieceEnd p y r.routing i₁) := by
  simp only [laneRouteOf, hn] at h
  unfold routeOf at h
  split at h
  · simp at h
  · next pcs hp =>
    simp only [Except.ok.injEq] at h
    subst h
    have hz := mapOk_zipped _ _ _ hp
    have hz' : Zipped (fun i pc => pc.head? = some (pieceStart p y r.routing i) ∧
        pc.getLast? = some (pieceEnd p y r.routing i)) (edgesOf p o) pcs :=
      Zipped.imp _ _ (fun i _ pc hpc =>
        ⟨(pieceOf_basic hpc).1, (pieceOf_basic hpc).2.1⟩) hz
    exact ⟨by rw [dedup_head]; exact flatten_head _ pcs hz' i₀ h0,
      by rw [dedup_getLast]; exact flatten_last _ pcs hz' i₁ h1⟩

theorem laneRouteOf_reverse_endpoints {slot : Int} {p : Proper} {y top heights : List Int}
    {r : LaneRouting} {o : Nat} {run : ReversedLane} {rt : EdgeRoute}
    (hs : r.runs.find? (fun run => run.original == o) = some run)
    (h : laneRouteOf slot p y top heights r o = .ok rt) :
    rt.points.head? = some ⟨run.sourceX, yAt y run.sourceNode⟩ ∧
      rt.points.getLast? =
        some ⟨run.targetX, tailPortY p y run.targetNode⟩ := by
  simp only [laneRouteOf, hs] at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    rw [dedup_head, dedup_getLast]
    exact reversedPoints_endpoints _ _ _ _ _ _ _
  · simp at h

theorem laneSemantic_endpoints {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {reversed : List Bool} {widths : List Int} {lr : LaneRouting}
    {routes : List EdgeRoute}
    (hr : routeWithLanes slot p layers x reversed widths = .ok lr)
    (h : routePointsWithLanes slot p layers x y top lr = .ok routes) :
    ∀ rt ∈ routes, ∀ i₀ i₁, (edgesOf p rt.original).head? = some i₀ →
      (edgesOf p rt.original).getLast? = some i₁ →
      if reversed.getD rt.original false then
        rt.points.head? = some ⟨lr.routing.targetX.getD i₁ 0, yAt y (edgeAt p i₁).head⟩ ∧
        rt.points.getLast? = some ⟨lr.routing.sourceX.getD i₀ 0, tailPortY p y (edgeAt p i₀).tail⟩
      else
        rt.points.head? = some (pieceStart p y lr.routing i₀) ∧
        rt.points.getLast? = some (pieceEnd p y lr.routing i₁) := by
  intro rt hrt i₀ i₁ h0 h1
  obtain ⟨ho, he⟩ := routePointsWithLanes_mem h hrt
  obtain ⟨base, hb, _, hlr⟩ := routeWithLanes_spec hr
  have hruns : lr.runs = plannedLanes slot p base x reversed widths := by
    rw [hlr]; rfl
  cases hf : lr.runs.find? (fun run => run.original == rt.original) with
  | none =>
    have hn : reversed.getD rt.original false = false := by
      apply Classical.byContradiction
      intro hn
      have ht : reversed.getD rt.original false = true := by cases he : reversed.getD rt.original false <;> simp_all
      have hne : (edgesOf p rt.original).isEmpty = false := by
        cases he : edgesOf p rt.original <;> simp_all
      obtain ⟨run, hm, hor⟩ := plannedLane_exists (base := base) (x := x) (widths := widths) ho ht hne
      have hn := List.find?_eq_none.mp hf run (by rw [hruns]; exact hm)
      exact hn (by simp only [hor, beq_self_eq_true])
    simp only [hn, Bool.false_eq_true, ↓reduceIte]
    exact laneRouteOf_forward_endpoints hf he h0 h1
  | some run =>
    have hm : run ∈ plannedLanes slot p base x reversed widths := by
      rw [← hruns]; exact List.mem_of_find?_eq_some hf
    have hor : run.original = rt.original := by
      simpa only [beq_iff_eq] using List.find?_some hf
    have hrev := plannedLane_reversed hm
    rw [hor] at hrev
    simp only [hrev, ↓reduceIte]
    have hmends := plannedLane_endpoints hm (by rw [hor]; exact h0) (by rw [hor]; exact h1)
    have hends := laneRouteOf_reverse_endpoints hf he
    rcases hmends with ⟨hsx, htx, hsn, htn, _, _, _⟩
    rw [hsx, htx, hsn, htn] at hends
    have hs : lr.routing.sourceX = base.sourceX := by rw [hlr]; rfl
    have ht : lr.routing.targetX = base.targetX := by rw [hlr]; rfl
    simpa only [hs, ht] using hends

theorem laneRight_nonneg (p : Proper) (x : List Int) : 0 ≤ laneRight p x :=
  foldl_max_ge _ _ _

theorem plannedLane_right_strict {slot : Int} {p : Proper} {base : Routing} {x : List Int}
    {reversed : List Bool} {widths : List Int} {run : ReversedLane}
    (hs : 0 ≤ slot) (hm : run ∈ plannedLanes slot p base x reversed widths) :
    laneRight p x + slot ≤ run.lane := by
  obtain ⟨o, index, _, rfl⟩ := plannedLanes_mem hm
  have hmax : 0 ≤ (laneOriginals p reversed).foldl
      (fun w o => max w (widths.getD o 0)) 0 := by
    have key := foldl_max_ge (fun o => widths.getD o 0) (laneOriginals p reversed) 0
    exact key
  have hprod := Int.mul_nonneg (Int.natCast_nonneg index) (by omega : 0 ≤
    2 * slot + (laneOriginals p reversed).foldl (fun w o => max w (widths.getD o 0)) 0)
  dsimp only [makeLane]
  omega

theorem plannedLane_right {slot : Int} {p : Proper} {base : Routing} {x : List Int}
    {reversed : List Bool} {widths : List Int} {run : ReversedLane}
    (hs : 0 ≤ slot) (hm : run ∈ plannedLanes slot p base x reversed widths) :
    laneRight p x ≤ run.lane := by
  have := plannedLane_right_strict hs hm
  omega


theorem laneRouteOf_reverse_avoids {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {lr : LaneRouting} {run : ReversedLane} {o : Nat} {rt : EdgeRoute}
    {v : Nat}
    (hf : lr.runs.find? (fun run => run.original == o) = some run)
    (he : laneRouteOf slot p y top (layers.map (layerHeight p)) lr o = .ok rt)
    (hG : (routeGeo p layers x y top).Ok p.nodes.length layers.length)
    (hs : run.sourceNode < p.nodes.length) (ht : run.targetNode < p.nodes.length)
    (hv : v < p.nodes.length) (hvs : v ≠ run.sourceNode) (hvt : v ≠ run.targetNode)
    (hsr : (rk p.rank run.sourceNode).toNat = run.sourceGap + 1)
    (htr : (rk p.rank run.targetNode).toNat = run.targetGap)
    (htg : run.targetGap + 1 < layers.length)
    (hsx : (boxRect p x y run.sourceNode).x ≤ run.sourceX ∧
      run.sourceX ≤ (boxRect p x y run.sourceNode).x + (boxRect p x y run.sourceNode).w)
    (htx : (boxRect p x y run.targetNode).x ≤ run.targetX ∧
      run.targetX ≤ (boxRect p x y run.targetNode).x + (boxRect p x y run.targetNode).w)
    (hcs : top.getD run.sourceGap 0 + (layers.map (layerHeight p)).getD run.sourceGap 0 ≤
        reverseRunMid slot top (layers.map (layerHeight p)) lr.routing run.sourceGap run.sourceSegment ∧
      reverseRunMid slot top (layers.map (layerHeight p)) lr.routing run.sourceGap run.sourceSegment ≤
        top.getD (run.sourceGap + 1) 0)
    (hct : top.getD run.targetGap 0 + (layers.map (layerHeight p)).getD run.targetGap 0 ≤
        reverseRunMid slot top (layers.map (layerHeight p)) lr.routing run.targetGap run.targetSegment ∧
      reverseRunMid slot top (layers.map (layerHeight p)) lr.routing run.targetGap run.targetSegment ≤
        top.getD (run.targetGap + 1) 0)
    (hvpos : 0 < nodeH p v)
    (htrun : (frameKind p run.targetNode ≠ -2 ∧ run.targetRun = run.targetX) ∨
      (frameKind p run.targetNode = -2 ∧
        run.targetRun = xAt x run.targetNode - Int.fdiv (nodeW p run.targetNode) 2))
    (hlane : (boxRect p x y v).x + (boxRect p x y v).w ≤ run.lane) :
    ¬ Polyline.hitsRect rt.points (boxRect p x y v) := by
  simp only [laneRouteOf, hf] at he
  split at he
  · simp only [Except.ok.injEq] at he
    subst he
    dsimp only
    apply Polyline.not_hits_of_allMiss
    rw [allSegsMiss_iff]
    apply pairsAll_dedup
    rw [← allSegsMiss_iff]
    change Polyline.allSegsMiss
      [⟨run.sourceX, yAt y run.sourceNode⟩,
        ⟨run.sourceX, reverseRunMid slot top (layers.map (layerHeight p)) lr.routing run.sourceGap run.sourceSegment⟩,
        ⟨run.lane, reverseRunMid slot top (layers.map (layerHeight p)) lr.routing run.sourceGap run.sourceSegment⟩,
        ⟨run.lane, reverseRunMid slot top (layers.map (layerHeight p)) lr.routing run.targetGap run.targetSegment⟩,
        ⟨run.targetRun, reverseRunMid slot top (layers.map (layerHeight p)) lr.routing run.targetGap run.targetSegment⟩,
        ⟨run.targetRun, tailPortY p y run.targetNode⟩,
        ⟨run.targetX, tailPortY p y run.targetNode⟩]
      ((routeGeo p layers x y top).rect v)
    have hy : tailPortY p y run.targetNode = yAt y run.targetNode + nodeH p run.targetNode := by
      by_cases htop : frameKind p run.targetNode = -2
      · have hflat : nodeH p run.targetNode = 0 :=
          hG.frame_flat run.targetNode ht (Or.inl htop)
        rw [tailPortY, ite_eq_left htop, hflat, Int.add_zero]
      · rw [tailPortY, ite_eq_right htop]
    rw [hy]
    exact reversedSevenPoint_avoids (G := routeGeo p layers x y top) hG hs ht hv hvs hvt hvpos
      hsr htr htg hsx htx htrun hcs.1 hcs.2 hct.1 hct.2
      (by simpa only [routeGeo, Geo.rect, boxRect, Int.min_self] using hlane)
  · simp at he

theorem laneSemantic_orthogonal {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {reversed : List Bool} {widths : List Int} {lr : LaneRouting}
    {routes : List EdgeRoute} (hP : ProperShape p)
    (hr : routeWithLanes slot p layers x reversed widths = .ok lr)
    (h : routePointsWithLanes slot p layers x y top lr = .ok routes) :
    ∀ rt ∈ routes, Polyline.isOrthogonal rt.points = true := by
  intro rt hrt
  obtain ⟨_, he⟩ := routePointsWithLanes_mem h hrt
  obtain ⟨base, hb, _, hlr⟩ := routeWithLanes_spec hr
  cases hf : lr.runs.find? (fun run => run.original == rt.original) with
  | some run =>
    simp only [laneRouteOf, hf] at he
    split at he
    · simp only [Except.ok.injEq] at he
      have hpts := congrArg EdgeRoute.points he
      rw [← hpts]
      dsimp only
      rw [isOrthogonal_iff]
      apply pairsAll_dedup
      rw [← isOrthogonal_iff]
      exact reversedPoints_orthogonal _ _ _ _ _ _ _
    · simp at he
  | none =>
    simp only [laneRouteOf, hf] at he
    unfold routeOf at he
    split at he
    · simp at he
    · next pcs hpcs =>
      simp only [Except.ok.injEq] at he
      have hpts := congrArg EdgeRoute.points he
      rw [← hpts]
      rw [isOrthogonal_iff]
      apply pairsAll_dedup
      refine pairsAll_flatten_of _ (pieceStart p y lr.routing) (pieceEnd p y lr.routing)
        (ChainLink p) ?_ (edgesOf p rt.original) pcs ?_ (hP rt.original)
      · intro i j hij
        have hc := chain_junction_orthogonal (y := y) hb hij
        have hs : lr.routing.sourceX = base.sourceX := by rw [hlr]; rfl
        have ht : lr.routing.targetX = base.targetX := by rw [hlr]; rfl
        simpa only [pieceStart, pieceEnd, hs, ht] using hc
      · exact Zipped.imp _ _ (fun i _ pc hpc => pieceOf_basic hpc)
          (mapOk_zipped _ _ _ hpcs)

theorem laneRun_node_facts {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x : List Int} {reversed : List Bool} {widths : List Int} {lr : LaneRouting}
    (hr : routeWithLanes slot p layers x reversed widths = .ok lr)
    {run : ReversedLane} (hm : run ∈ lr.runs) :
    run.sourceNode < p.nodes.length ∧ run.targetNode < p.nodes.length ∧
      (rk p.rank run.sourceNode).toNat = run.sourceGap + 1 ∧
      (rk p.rank run.targetNode).toNat = run.targetGap ∧
      run.targetGap + 1 < layers.length ∧
      xAt x run.sourceNode - Int.fdiv (nodeW p run.sourceNode) 2 ≤ run.sourceX ∧
      run.sourceX ≤ xAt x run.sourceNode - Int.fdiv (nodeW p run.sourceNode) 2 + nodeW p run.sourceNode ∧
      xAt x run.targetNode - Int.fdiv (nodeW p run.targetNode) 2 ≤ run.targetX ∧
      run.targetX ≤ xAt x run.targetNode - Int.fdiv (nodeW p run.targetNode) 2 + nodeW p run.targetNode ∧
      (xAt x run.targetNode - Int.fdiv (nodeW p run.targetNode) 2 ≤ run.targetRun ∧
        run.targetRun ≤ xAt x run.targetNode - Int.fdiv (nodeW p run.targetNode) 2 +
          nodeW p run.targetNode) ∧
      ((frameKind p run.targetNode ≠ -2 ∧ run.targetRun = run.targetX) ∨
        (frameKind p run.targetNode = -2 ∧
          run.targetRun = xAt x run.targetNode - Int.fdiv (nodeW p run.targetNode) 2)) := by
  obtain ⟨base, hb, _, hlr⟩ := routeWithLanes_spec hr
  have hmem : run ∈ plannedLanes slot p base x reversed widths := by
    rw [hlr] at hm; exact hm
  obtain ⟨o, index, hq, rfl⟩ := plannedLanes_mem hmem
  have hom : o ∈ laneOriginals p reversed := by
    rw [← List.zipIdx_map_fst 0 (laneOriginals p reversed)]
    exact List.mem_map.mpr ⟨(o, index), hq, rfl⟩
  have hne : (edgesOf p o).isEmpty = false := by
    simp only [laneOriginals, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hom
    exact hom.2.2
  have hfirst : (edgesOf p o).headD 0 ∈ edgesOf p o := by
    cases he : edgesOf p o with
    | nil => simp [he] at hne
    | cons a as => simp
  have hlast : (edgesOf p o).getLast?.getD 0 ∈ edgesOf p o := by
    cases he : (edgesOf p o).getLast? with
    | none => have := List.getLast?_eq_none_iff.mp he; simp [this] at hne
    | some a => simpa only [he, Option.getD_some] using List.mem_of_getLast? he
  have hi0 := mem_edgesOf hfirst
  have hi1 := mem_edgesOf hlast
  have hl := (route_spec hb).1
  have hedge := (layersOk_spec hl).2.2.2.2
  have h0 := hedge _ hi0
  have h1 := hedge _ hi1
  have hc := (layersOk_spec hl).2.2.2.1
  obtain ⟨l, hll, _, hn⟩ := hc _ h0.1
  obtain ⟨l', hll', _, hn'⟩ := hc _ h1.1
  have hgap := (route_segment_facts hb hi0).1
  have pr0 := port_ranges hb hi0
  have pr1 := port_ranges hb hi1
  dsimp only [makeLane]
  refine ⟨h1.2.1, h0.1, ?_, rfl, hgap, pr1.2.2.1, pr1.2.2.2, pr0.1, pr0.2.1,
    run_ranges hb hi0, run_cases hb hi0⟩
  unfold gapOf
  omega

theorem laneRun_right_bound {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y : List Int} {reversed : List Bool} {widths : List Int} {lr : LaneRouting}
    (hr : routeWithLanes slot p layers x reversed widths = .ok lr)
    {run : ReversedLane} (hm : run ∈ lr.runs) {v : Nat} (hv : v < p.nodes.length) :
    (boxRect p x y v).x + (boxRect p x y v).w ≤ run.lane := by
  have hext : (0 : Int) ≤ ((p.nodes.getD v default).node.loopExtent : Int) :=
    Int.natCast_nonneg _
  obtain ⟨base, hb, hs, hlr⟩ := routeWithLanes_spec hr
  have hmem : run ∈ plannedLanes slot p base x reversed widths := by
    rw [hlr] at hm; exact hm
  have hl := plannedLane_right (by omega : 0 ≤ slot) hmem
  have hbnd := laneRight_bound p x hv
  dsimp only [boxRect]
  omega

theorem laneRun_port_ne_lane {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x : List Int} {reversed : List Bool} {widths : List Int} {lr : LaneRouting}
    (hr : routeWithLanes slot p layers x reversed widths = .ok lr)
    {run : ReversedLane} (hm : run ∈ lr.runs) :
    run.sourceX ≠ run.lane ∧ run.targetRun ≠ run.lane := by
  have nf := laneRun_node_facts hr hm
  obtain ⟨base, hb, hs, hlr⟩ := routeWithLanes_spec hr
  have hmem : run ∈ plannedLanes slot p base x reversed widths := by
    rw [hlr] at hm; exact hm
  have hstrict := plannedLane_right_strict (by omega : 0 ≤ slot) hmem
  have hbs := laneRight_bound p x nf.1
  have hbt := laneRight_bound p x nf.2.1
  have hsn : (0 : Int) ≤ ((p.nodes.getD run.sourceNode default).node.loopExtent : Int) :=
    Int.natCast_nonneg _
  have htn : (0 : Int) ≤ ((p.nodes.getD run.targetNode default).node.loopExtent : Int) :=
    Int.natCast_nonneg _
  rcases nf with ⟨_, _, _, _, _, _, hsp, _, _, hrr, _⟩
  constructor <;> omega

theorem midOf_eq_reverseRunMid (p : Proper) (slot : Int) (top heights : List Int) (r : Routing) (i : Nat) :
    midOf p slot top heights r i = reverseRunMid slot top heights r (gapOf p i) (r.segment.getD i 0) :=
  rfl

theorem reverseRunMid_eq_of_segment {slot : Int} {top heights : List Int} {r : Routing}
    {gap segment : Nat} {s : RoutingSegment}
    (hs : s = (r.gaps.getD gap default).segments.getD segment default) :
    reverseRunMid slot top heights r gap segment =
      top.getD gap 0 + heights.getD gap 0 + slot * (s.slot + 1) + Int.fdiv slot 2 := by
  unfold reverseRunMid
  rw [← hs]

theorem slot_coordinate_ne_of_slot_ne {slot : Int} (hslot : 1 ≤ slot)
    {base : Int} {s_slot t_slot : Int} (hne : s_slot ≠ t_slot) :
    base + slot * (s_slot + 1) + Int.fdiv slot 2 ≠
    base + slot * (t_slot + 1) + Int.fdiv slot 2 := by
  intro heq
  have hmul : slot * (s_slot + 1) = slot * (t_slot + 1) := by omega
  have hpos : slot ≠ 0 := by omega
  have hnext := Int.eq_of_mul_eq_mul_left hpos hmul
  have : s_slot = t_slot := by omega
  exact hne this

theorem reverseRunMid_ne_of_slot_ne {slot : Int} {top heights : List Int} {r : Routing}
    {gap i j : Nat} (hslot : 1 ≤ slot)
    (hne : ((r.gaps.getD gap default).segments.getD i default).slot ≠
           ((r.gaps.getD gap default).segments.getD j default).slot) :
    reverseRunMid slot top heights r gap i ≠ reverseRunMid slot top heights r gap j := by
  unfold reverseRunMid
  apply slot_coordinate_ne_of_slot_ne hslot hne

theorem midOf_ne_of_slot_ne {p : Proper} {slot : Int} {top heights : List Int} {r : Routing}
    {i j : Nat} (hslot : 1 ≤ slot) (hgap : gapOf p i = gapOf p j)
    (hne : ((r.gaps.getD (gapOf p i) default).segments.getD (r.segment.getD i 0) default).slot ≠
           ((r.gaps.getD (gapOf p j) default).segments.getD (r.segment.getD j 0) default).slot) :
    midOf p slot top heights r i ≠ midOf p slot top heights r j := by
  rw [midOf_eq_reverseRunMid, midOf_eq_reverseRunMid, ← hgap]
  apply reverseRunMid_ne_of_slot_ne hslot
  intro heq
  apply hne
  rw [heq, hgap]

theorem laneTrunkCoordinates_separate {slot : Int} {top heights : List Int}
    {p : Proper} {layers : List (List Nat)} {x : List Int} {reversed : List Bool}
    {widths : List Int} {lr : LaneRouting}
    (hr : routeWithLanes slot p layers x reversed widths = .ok lr) :
    ∀ g ∈ lr.routing.gaps, ∀ s ∈ g.segments, ∀ t ∈ g.segments,
      s ≠ t → segConflict s t = true →
      ∀ (gap i j : Nat), lr.routing.gaps.getD gap default = g →
        g.segments.getD i default = s → g.segments.getD j default = t →
        reverseRunMid slot top heights lr.routing gap i ≠
        reverseRunMid slot top heights lr.routing gap j := by
  intro g hg s hs t ht hne hc gap i j hgap hsi htj
  have hslot_ne : s.slot ≠ t.slot :=
    laneSlots_separate_overlapping_segments hr g hg s hs t ht hne hc
  obtain ⟨_, _, hslot, _⟩ := routeWithLanes_spec hr
  have hne_slots : ((lr.routing.gaps.getD gap default).segments.getD i default).slot ≠
                   ((lr.routing.gaps.getD gap default).segments.getD j default).slot := by
    rw [hgap, hsi, htj]
    exact hslot_ne
  exact reverseRunMid_ne_of_slot_ne hslot hne_slots

theorem idxOf_eq_iff_eq_of_mem {α : Type} [DecidableEq α] {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) :
    l.idxOf a = l.idxOf b ↔ a = b := by
  constructor
  · intro h
    have hka := List.idxOf_lt_length_of_mem ha
    have hkb := List.idxOf_lt_length_of_mem hb
    have hea : l[l.idxOf a]? = some a := by
      rw [List.getElem?_eq_getElem hka, List.getElem_idxOf hka]
    have heb : l[l.idxOf b]? = some b := by
      rw [List.getElem?_eq_getElem hkb, List.getElem_idxOf hkb]
    have hopt : (some a : Option α) = some b := by
      rw [← hea, h, heb]
    exact Option.some.inj hopt
  · intro h
    rw [h]

theorem segKey_mem_gapKeys {p : Proper} {i : Nat} (hi : i < p.edges.length) :
    segKey p i ∈ gapKeys p (gapOf p i) := by
  simp only [gapKeys, List.mem_eraseDups, List.mem_map]
  exact ⟨i, by simp [gapEdges, hi], rfl⟩

theorem route_segment_getD {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r) {i : Nat} (hi : i < p.edges.length) :
    r.segment.getD i 0 = (gapKeys p (gapOf p i)).idxOf (segKey p i) := by
  obtain ⟨_, _, _, _, _, _, hseg⟩ := route_spec hr
  rw [hseg]
  exact getD_map_range (fun k => (gapKeys p (gapOf p k)).idxOf (segKey p k)) p.edges.length i hi 0

theorem route_segment_eq_iff_segKey_eq {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r)
    {i j : Nat} (hi : i < p.edges.length) (hj : j < p.edges.length)
    (hgap : gapOf p i = gapOf p j) :
    r.segment.getD i 0 = r.segment.getD j 0 ↔ segKey p i = segKey p j := by
  rw [route_segment_getD hr hi, route_segment_getD hr hj, hgap]
  have hki : segKey p i ∈ gapKeys p (gapOf p j) := by
    rw [← hgap]
    exact segKey_mem_gapKeys hi
  have hkj : segKey p j ∈ gapKeys p (gapOf p j) := segKey_mem_gapKeys hj
  exact idxOf_eq_iff_eq_of_mem hki hkj

theorem route_segment_lt_gap_segments_length {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r)
    {i : Nat} (hi : i < p.edges.length) (hg : gapOf p i + 1 < layers.length) :
    r.segment.getD i 0 < (r.gaps.getD (gapOf p i) default).segments.length := by
  obtain ⟨_, _, _, _, _, hgaps, _⟩ := route_spec hr
  rw [route_segment_getD hr hi]
  have hgap_eq : r.gaps.getD (gapOf p i) default =
      numberGap (gapSegments p r.sourceRun r.targetX (gapOf p i)) := by
    rw [hgaps]
    exact getD_map_range _ _ _ (by omega) _
  have hkey := segKey_mem_gapKeys hi
  have hk := List.idxOf_lt_length_of_mem hkey
  rw [hgap_eq]
  simp only [numberGap, gapSegments, List.length_map, List.length_range]
  exact hk

theorem route_segment_tail_head {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r)
    {i : Nat} (hi : i < p.edges.length) (hg : gapOf p i + 1 < layers.length) :
    ((r.gaps.getD (gapOf p i) default).segments.getD (r.segment.getD i 0) default).tail = (edgeAt p i).tail ∧
    ((r.gaps.getD (gapOf p i) default).segments.getD (r.segment.getD i 0) default).head = (edgeAt p i).head := by
  obtain ⟨_, _, _, _, _, hgaps, hseg⟩ := route_spec hr
  have hgap : r.gaps.getD (gapOf p i) default =
      numberGap (gapSegments p r.sourceRun r.targetX (gapOf p i)) := by
    rw [hgaps]
    exact getD_map_range _ _ _ (by omega) _
  have hsegi : r.segment.getD i 0 = (gapKeys p (gapOf p i)).idxOf (segKey p i) := by
    rw [hseg]
    exact getD_map_range _ _ _ hi _
  have hkey : segKey p i ∈ gapKeys p (gapOf p i) := segKey_mem_gapKeys hi
  have hk : (gapKeys p (gapOf p i)).idxOf (segKey p i) < (gapKeys p (gapOf p i)).length :=
    List.idxOf_lt_length_of_mem hkey
  have hsl : (gapSegments p r.sourceRun r.targetX (gapOf p i)).length =
      (gapKeys p (gapOf p i)).length := by
    simp [gapSegments]
  have hidxl : (gapKeys p (gapOf p i)).idxOf (segKey p i) < (gapSegments p r.sourceRun r.targetX (gapOf p i)).length := by
    rw [hsl]; exact hk
  have hG : (numberGap (gapSegments p r.sourceRun r.targetX (gapOf p i))).segments.getD ((gapKeys p (gapOf p i)).idxOf (segKey p i)) default =
      { (gapSegments p r.sourceRun r.targetX (gapOf p i)).getD ((gapKeys p (gapOf p i)).idxOf (segKey p i)) default with
        slot := numberSlots (gapSegments p r.sourceRun r.targetX (gapOf p i)) ((gapKeys p (gapOf p i)).idxOf (segKey p i)) } := by
    simp only [numberGap]
    exact getD_map_range _ _ _ hidxl _
  have hseg' : (gapSegments p r.sourceRun r.targetX (gapOf p i)).getD
      ((gapKeys p (gapOf p i)).idxOf (segKey p i)) default =
      buildSegment p r.sourceRun r.targetX (gapOf p i) (segKey p i) := by
    have := List.getElem_idxOf hk
    simp only [gapSegments, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk, this]
    rfl
  rw [hgap, hsegi, hG, hseg']
  unfold buildSegment
  simp only [segKey]
  exact ⟨trivial, trivial⟩

theorem segKey_ne_iff_tail_ne_or_head_ne (p : Proper) (i j : Nat) :
    segKey p i ≠ segKey p j ↔ (edgeAt p i).tail ≠ (edgeAt p j).tail ∨ (edgeAt p i).head ≠ (edgeAt p j).head := by
  constructor
  · intro h
    by_cases ht : (edgeAt p i).tail = (edgeAt p j).tail
    · by_cases hh : (edgeAt p i).head = (edgeAt p j).head
      · exfalso
        apply h
        show ((edgeAt p i).tail, (edgeAt p i).head) = ((edgeAt p j).tail, (edgeAt p j).head)
        rw [ht, hh]
      · exact Or.inr hh
    · exact Or.inl ht
  · intro h heq
    have h1 : (edgeAt p i).tail = (edgeAt p j).tail := congrArg Prod.fst heq
    have h2 : (edgeAt p i).head = (edgeAt p j).head := congrArg Prod.snd heq
    rcases h with ht | hh
    · exact ht h1
    · exact hh h2

theorem route_segments_tail_head_ne_iff_segKey_ne {p : Proper} {layers : List (List Nat)}
    {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r)
    {i j : Nat} (hi : i < p.edges.length) (hj : j < p.edges.length)
    (hgap : gapOf p i = gapOf p j) (hg : gapOf p i + 1 < layers.length) :
    (((r.gaps.getD (gapOf p i) default).segments.getD (r.segment.getD i 0) default).tail ≠
     ((r.gaps.getD (gapOf p j) default).segments.getD (r.segment.getD j 0) default).tail ∨
     ((r.gaps.getD (gapOf p i) default).segments.getD (r.segment.getD i 0) default).head ≠
     ((r.gaps.getD (gapOf p j) default).segments.getD (r.segment.getD j 0) default).head) ↔
    segKey p i ≠ segKey p j := by
  have hthi := route_segment_tail_head hr hi hg
  have hgj : gapOf p j + 1 < layers.length := by rwa [← hgap]
  have hthj := route_segment_tail_head hr hj hgj
  rw [hthi.1, hthi.2, hthj.1, hthj.2]
  exact (segKey_ne_iff_tail_ne_or_head_ne p i j).symm

theorem midOf_eq_of_segment_eq (p : Proper) (slot : Int) (top heights : List Int) (r : Routing)
    {i j : Nat} (hgap : gapOf p i = gapOf p j) (hseg : r.segment.getD i 0 = r.segment.getD j 0) :
    midOf p slot top heights r i = midOf p slot top heights r j := by
  unfold midOf
  rw [hgap, hseg]

theorem midOf_eq_of_segKey_eq {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r)
    (slot : Int) (top heights : List Int)
    {i j : Nat} (hi : i < p.edges.length) (hj : j < p.edges.length)
    (hgap : gapOf p i = gapOf p j) (hkey : segKey p i = segKey p j) :
    midOf p slot top heights r i = midOf p slot top heights r j := by
  have hseg : r.segment.getD i 0 = r.segment.getD j 0 :=
    (route_segment_eq_iff_segKey_eq hr hi hj hgap).mpr hkey
  exact midOf_eq_of_segment_eq p slot top heights r hgap hseg
end RouteImpl
export RouteImpl (route routePointsWith routePoints ProperShape CoordFacts IsReal boxRect edgesOf
  edgeAt pieceStart pieceEnd frameKind segConflict sourcePort targetPort
  GapDeclsDistinct reverseRunMid midOf runOf pieceOf routeOf reversedPoints laneRouteOf
  routeWithLanes routePointsWithLanes mapOk_zipped mapOk_mem
  dedupFrom dedup pieceOf_cases mapOk layerHeight
  ReversedLane LaneRouting routePointsWithLanes_mem)

theorem forward_route_orthogonal {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {r : Routing} {routes : List EdgeRoute} (hP : ProperShape p)
    (hr : route p layers x = .ok r)
    (h : routePointsWith slot p layers x y top r = .ok routes) :
    ∀ rt ∈ routes, Polyline.isOrthogonal rt.points = true :=
  RouteImpl.route_orthogonal_aux hP hr h

theorem route_orthogonal {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {reversed : List Bool} {widths : List Int}
    {lr : RouteImpl.LaneRouting} {routes : List EdgeRoute} (hP : ProperShape p)
    (hr : RouteImpl.routeWithLanes slot p layers x reversed widths = .ok lr)
    (h : RouteImpl.routePointsWithLanes slot p layers x y top lr = .ok routes) :
    ∀ rt ∈ routes, Polyline.isOrthogonal rt.points = true :=
  RouteImpl.laneSemantic_orthogonal hP hr h

theorem forward_route_endpoints_on_ports {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {r : Routing} {routes : List EdgeRoute}
    (hr : route p layers x = .ok r) (h : routePointsWith slot p layers x y top r = .ok routes) :
    ∀ rt ∈ routes, ∀ i₀ i₁, (edgesOf p rt.original).head? = some i₀ →
      (edgesOf p rt.original).getLast? = some i₁ →
      ∃ px qx, sourcePort p x i₀ = .ok px ∧ targetPort p x i₁ = .ok qx ∧
        (boxRect p x y (edgeAt p i₀).tail).x ≤ px ∧
        px ≤ (boxRect p x y (edgeAt p i₀).tail).x + (boxRect p x y (edgeAt p i₀).tail).w ∧
        (boxRect p x y (edgeAt p i₁).head).x ≤ qx ∧
        qx ≤ (boxRect p x y (edgeAt p i₁).head).x + (boxRect p x y (edgeAt p i₁).head).w ∧
        rt.points.head? = some ⟨px, if frameKind p (edgeAt p i₀).tail = -2 then
          (boxRect p x y (edgeAt p i₀).tail).y else
          (boxRect p x y (edgeAt p i₀).tail).y + (boxRect p x y (edgeAt p i₀).tail).h⟩ ∧
        rt.points.getLast? = some ⟨qx, (boxRect p x y (edgeAt p i₁).head).y⟩ :=
  RouteImpl.route_endpoints_aux hr h

theorem route_endpoints_on_ports {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {reversed : List Bool} {widths : List Int}
    {lr : RouteImpl.LaneRouting} {routes : List EdgeRoute}
    (hr : RouteImpl.routeWithLanes slot p layers x reversed widths = .ok lr)
    (h : RouteImpl.routePointsWithLanes slot p layers x y top lr = .ok routes) :
    ∀ rt ∈ routes, ∀ i₀ i₁, (edgesOf p rt.original).head? = some i₀ →
      (edgesOf p rt.original).getLast? = some i₁ →
      ∃ px qx,
        sourcePort p x i₀ = .ok px ∧ targetPort p x i₁ = .ok qx ∧
        (boxRect p x y (edgeAt p i₀).tail).x ≤ px ∧
        px ≤ (boxRect p x y (edgeAt p i₀).tail).x + (boxRect p x y (edgeAt p i₀).tail).w ∧
        (boxRect p x y (edgeAt p i₁).head).x ≤ qx ∧
        qx ≤ (boxRect p x y (edgeAt p i₁).head).x + (boxRect p x y (edgeAt p i₁).head).w ∧
        (if reversed.getD rt.original false then
          rt.points.head? = some ⟨qx, (boxRect p x y (edgeAt p i₁).head).y⟩ ∧
          rt.points.getLast? = some ⟨px, if frameKind p (edgeAt p i₀).tail = -2 then
            (boxRect p x y (edgeAt p i₀).tail).y else
            (boxRect p x y (edgeAt p i₀).tail).y + (boxRect p x y (edgeAt p i₀).tail).h⟩
        else
          rt.points.head? = some ⟨px, if frameKind p (edgeAt p i₀).tail = -2 then
            (boxRect p x y (edgeAt p i₀).tail).y else
            (boxRect p x y (edgeAt p i₀).tail).y + (boxRect p x y (edgeAt p i₀).tail).h⟩ ∧
          rt.points.getLast? = some ⟨qx, (boxRect p x y (edgeAt p i₁).head).y⟩) := by
  intro rt hrt i₀ i₁ h0 h1
  obtain ⟨base, hb, _, hlr⟩ := RouteImpl.routeWithLanes_spec hr
  have hports := RouteImpl.laneSemantic_endpoints hr h rt hrt i₀ i₁ h0 h1
  have hi0 := RouteImpl.mem_edgesOf (RouteImpl.mem_of_head' h0)
  have hi1 := RouteImpl.mem_edgesOf (List.mem_of_getLast? h1)
  have pr0 := RouteImpl.port_ranges hb hi0
  have pr1 := RouteImpl.port_ranges hb hi1
  have hp := (RouteImpl.route_spec hb).2.2.2.2.1
  refine ⟨base.sourceX.getD i₀ 0, base.targetX.getD i₁ 0,
    (hp i₀ hi0).1, (hp i₁ hi1).2, pr0.1, pr0.2.1, pr1.2.2.1, pr1.2.2.2, ?_⟩
  have hs : lr.routing.sourceX = base.sourceX := by rw [hlr]; rfl
  have ht : lr.routing.targetX = base.targetX := by rw [hlr]; rfl
  simpa only [hs, ht, RouteImpl.pieceStart, RouteImpl.pieceEnd, boxRect,
    RouteImpl.tailPortY] using hports

theorem forward_route_avoids_nodes {slot gap : Int} {rankGap : Nat → Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {r : Routing} {routes : List EdgeRoute} (hP : ProperShape p)
    (hr : route p layers x = .ok r) (h : routePointsWith slot p layers x y top r = .ok routes)
    (hF : CoordFacts p layers x y top r gap rankGap slot) :
    ∀ rt ∈ routes, ∀ i₀ i₁, (edgesOf p rt.original).head? = some i₀ →
      (edgesOf p rt.original).getLast? = some i₁ →
      ∀ v, v < p.nodes.length → IsReal p v → v ≠ (edgeAt p i₀).tail → v ≠ (edgeAt p i₁).head →
        ¬ Polyline.hitsRect rt.points (boxRect p x y v) :=
  RouteImpl.route_avoids_aux hP hr h hF

theorem forward_slots_separate_overlapping_segments {p : Proper} {layers : List (List Nat)}
    {x : List Int} {r : Routing} (hr : route p layers x = .ok r) :
    ∀ g ∈ r.gaps, ∀ s ∈ g.segments, ∀ t ∈ g.segments,
      (s.tail ≠ t.tail ∨ s.head ≠ t.head) → segConflict s t = true → s.slot ≠ t.slot :=
  RouteImpl.slots_separate_aux hr

theorem slots_separate_overlapping_segments {slot : Int} {p : Proper}
    {layers : List (List Nat)} {x : List Int} {reversed : List Bool} {widths : List Int}
    {lr : RouteImpl.LaneRouting}
    (hr : RouteImpl.routeWithLanes slot p layers x reversed widths = .ok lr) :
    ∀ g ∈ lr.routing.gaps, ∀ s ∈ g.segments, ∀ t ∈ g.segments,
      (s.tail ≠ t.tail ∨ s.head ≠ t.head) → segConflict s t = true → s.slot ≠ t.slot := by
  intro g hg s hs t ht hne hc
  apply RouteImpl.laneSlots_separate_overlapping_segments hr g hg s hs t ht ?_ hc
  intro heq
  subst heq
  simp at hne

theorem normalize_shape {g : Graph} {rank : List Int} {p : Proper}
    (h : normalize g rank = .ok p) : ProperShape p :=
  RouteImpl.normalize_shape h

theorem reverseRunMid_ne_of_slot_ne {slot : Int} {top heights : List Int} {r : Routing}
    {gap i j : Nat} (hslot : 1 ≤ slot)
    (hne : ((r.gaps.getD gap default).segments.getD i default).slot ≠
           ((r.gaps.getD gap default).segments.getD j default).slot) :
    RouteImpl.reverseRunMid slot top heights r gap i ≠ RouteImpl.reverseRunMid slot top heights r gap j :=
  RouteImpl.reverseRunMid_ne_of_slot_ne hslot hne

theorem midOf_eq_reverseRunMid (p : Proper) (slot : Int) (top heights : List Int) (r : Routing) (i : Nat) :
    RouteImpl.midOf p slot top heights r i = RouteImpl.reverseRunMid slot top heights r (RouteImpl.gapOf p i) (r.segment.getD i 0) :=
  rfl

theorem midOf_ne_of_slot_ne {p : Proper} {slot : Int} {top heights : List Int} {r : Routing}
    {i j : Nat} (hslot : 1 ≤ slot) (hgap : RouteImpl.gapOf p i = RouteImpl.gapOf p j)
    (hne : ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD i 0) default).slot ≠
           ((r.gaps.getD (RouteImpl.gapOf p j) default).segments.getD (r.segment.getD j 0) default).slot) :
    RouteImpl.midOf p slot top heights r i ≠ RouteImpl.midOf p slot top heights r j :=
  RouteImpl.midOf_ne_of_slot_ne hslot hgap hne

theorem slots_separate_trunk_coordinates {slot : Int} {top heights : List Int} {p : Proper}
    {layers : List (List Nat)} {x : List Int} {reversed : List Bool} {widths : List Int}
    {lr : RouteImpl.LaneRouting}
    (hr : RouteImpl.routeWithLanes slot p layers x reversed widths = .ok lr) :
    ∀ g ∈ lr.routing.gaps, ∀ s ∈ g.segments, ∀ t ∈ g.segments,
      (s.tail ≠ t.tail ∨ s.head ≠ t.head) → segConflict s t = true →
      ∀ (gap i j : Nat), lr.routing.gaps.getD gap default = g →
        g.segments.getD i default = s → g.segments.getD j default = t →
        RouteImpl.reverseRunMid slot top heights lr.routing gap i ≠
        RouteImpl.reverseRunMid slot top heights lr.routing gap j := by
  intro g hg s hs t ht hne hc gap i j hgap hsi htj
  have hne' : s ≠ t := by
    intro heq
    subst heq
    rcases hne with h1 | h2
    · exact h1 rfl
    · exact h2 rfl
  exact RouteImpl.laneTrunkCoordinates_separate hr g hg s hs t ht hne' hc gap i j hgap hsi htj

theorem slots_separate_trunk_coordinates_of_indices {slot : Int} {top heights : List Int} {p : Proper}
    {layers : List (List Nat)} {x : List Int} {reversed : List Bool} {widths : List Int}
    {lr : RouteImpl.LaneRouting}
    (hr : RouteImpl.routeWithLanes slot p layers x reversed widths = .ok lr)
    {gap : Nat} (hgap : gap < lr.routing.gaps.length)
    {i j : Nat}
    (hi : i < (lr.routing.gaps.getD gap default).segments.length)
    (hj : j < (lr.routing.gaps.getD gap default).segments.length)
    (hne : ((lr.routing.gaps.getD gap default).segments.getD i default).tail ≠
           ((lr.routing.gaps.getD gap default).segments.getD j default).tail ∨
           ((lr.routing.gaps.getD gap default).segments.getD i default).head ≠
           ((lr.routing.gaps.getD gap default).segments.getD j default).head)
    (hc : segConflict ((lr.routing.gaps.getD gap default).segments.getD i default)
                      ((lr.routing.gaps.getD gap default).segments.getD j default) = true) :
    RouteImpl.reverseRunMid slot top heights lr.routing gap i ≠
    RouteImpl.reverseRunMid slot top heights lr.routing gap j := by
  have hg_eq : lr.routing.gaps.getD gap default = lr.routing.gaps[gap] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgap, Option.getD_some]
  have hg : lr.routing.gaps.getD gap default ∈ lr.routing.gaps := by
    rw [hg_eq]
    exact List.getElem_mem hgap
  have hi' : i < lr.routing.gaps[gap].segments.length := by
    rw [← hg_eq]
    exact hi
  have hj' : j < lr.routing.gaps[gap].segments.length := by
    rw [← hg_eq]
    exact hj
  have hget_i : lr.routing.gaps[gap].segments.getD i default = lr.routing.gaps[gap].segments[i] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  have hget_j : lr.routing.gaps[gap].segments.getD j default = lr.routing.gaps[gap].segments[j] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
  have hsi_mem : (lr.routing.gaps.getD gap default).segments.getD i default ∈ (lr.routing.gaps.getD gap default).segments := by
    rw [hg_eq, hget_i]
    exact List.getElem_mem hi'
  have htj_mem : (lr.routing.gaps.getD gap default).segments.getD j default ∈ (lr.routing.gaps.getD gap default).segments := by
    rw [hg_eq, hget_j]
    exact List.getElem_mem hj'
  exact slots_separate_trunk_coordinates hr (lr.routing.gaps.getD gap default) hg
    ((lr.routing.gaps.getD gap default).segments.getD i default) hsi_mem
    ((lr.routing.gaps.getD gap default).segments.getD j default) htj_mem
    hne hc gap i j rfl rfl rfl

theorem forward_slots_separate_trunk_coordinates {p : Proper} {layers : List (List Nat)}
    {x top heights : List Int} {r : Routing} {slot : Int}
    (hr : route p layers x = .ok r) (hslot : 1 ≤ slot)
    {gap : Nat} (hgap : gap < r.gaps.length)
    {i j : Nat}
    (hi : i < (r.gaps.getD gap default).segments.length)
    (hj : j < (r.gaps.getD gap default).segments.length)
    (hne : ((r.gaps.getD gap default).segments.getD i default).tail ≠
           ((r.gaps.getD gap default).segments.getD j default).tail ∨
           ((r.gaps.getD gap default).segments.getD i default).head ≠
           ((r.gaps.getD gap default).segments.getD j default).head)
    (hc : segConflict ((r.gaps.getD gap default).segments.getD i default)
                      ((r.gaps.getD gap default).segments.getD j default) = true) :
    RouteImpl.reverseRunMid slot top heights r gap i ≠
    RouteImpl.reverseRunMid slot top heights r gap j := by
  have hg_eq : r.gaps.getD gap default = r.gaps[gap] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgap, Option.getD_some]
  have hg : r.gaps.getD gap default ∈ r.gaps := by
    rw [hg_eq]
    exact List.getElem_mem hgap
  have hi' : i < r.gaps[gap].segments.length := by
    rw [← hg_eq]
    exact hi
  have hj' : j < r.gaps[gap].segments.length := by
    rw [← hg_eq]
    exact hj
  have hget_i : r.gaps[gap].segments.getD i default = r.gaps[gap].segments[i] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  have hget_j : r.gaps[gap].segments.getD j default = r.gaps[gap].segments[j] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
  have hsi_mem : (r.gaps.getD gap default).segments.getD i default ∈ (r.gaps.getD gap default).segments := by
    rw [hg_eq, hget_i]
    exact List.getElem_mem hi'
  have htj_mem : (r.gaps.getD gap default).segments.getD j default ∈ (r.gaps.getD gap default).segments := by
    rw [hg_eq, hget_j]
    exact List.getElem_mem hj'
  have hslot_ne := forward_slots_separate_overlapping_segments hr (r.gaps.getD gap default) hg
    ((r.gaps.getD gap default).segments.getD i default) hsi_mem
    ((r.gaps.getD gap default).segments.getD j default) htj_mem hne hc
  exact RouteImpl.reverseRunMid_ne_of_slot_ne hslot hslot_ne

theorem midOf_eq_of_segment_eq (p : Proper) (slot : Int) (top heights : List Int) (r : Routing)
    {i j : Nat} (hgap : RouteImpl.gapOf p i = RouteImpl.gapOf p j)
    (hseg : r.segment.getD i 0 = r.segment.getD j 0) :
    RouteImpl.midOf p slot top heights r i = RouteImpl.midOf p slot top heights r j :=
  RouteImpl.midOf_eq_of_segment_eq p slot top heights r hgap hseg

theorem route_segment_getD {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r) {i : Nat} (hi : i < p.edges.length) :
    r.segment.getD i 0 = (RouteImpl.gapKeys p (RouteImpl.gapOf p i)).idxOf (RouteImpl.segKey p i) :=
  RouteImpl.route_segment_getD hr hi

theorem route_segment_eq_iff_segKey_eq {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r)
    {i j : Nat} (hi : i < p.edges.length) (hj : j < p.edges.length)
    (hgap : RouteImpl.gapOf p i = RouteImpl.gapOf p j) :
    r.segment.getD i 0 = r.segment.getD j 0 ↔ RouteImpl.segKey p i = RouteImpl.segKey p j :=
  RouteImpl.route_segment_eq_iff_segKey_eq hr hi hj hgap

theorem midOf_eq_of_segKey_eq {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r)
    (slot : Int) (top heights : List Int)
    {i j : Nat} (hi : i < p.edges.length) (hj : j < p.edges.length)
    (hgap : RouteImpl.gapOf p i = RouteImpl.gapOf p j) (hkey : RouteImpl.segKey p i = RouteImpl.segKey p j) :
    RouteImpl.midOf p slot top heights r i = RouteImpl.midOf p slot top heights r j :=
  RouteImpl.midOf_eq_of_segKey_eq hr slot top heights hi hj hgap hkey

theorem route_segment_tail_head {p : Proper} {layers : List (List Nat)} {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r)
    {i : Nat} (hi : i < p.edges.length) (hg : RouteImpl.gapOf p i + 1 < layers.length) :
    ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD i 0) default).tail = (edgeAt p i).tail ∧
    ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD i 0) default).head = (edgeAt p i).head :=
  RouteImpl.route_segment_tail_head hr hi hg

theorem route_segments_tail_head_ne_iff_segKey_ne {p : Proper} {layers : List (List Nat)}
    {x : List Int} {r : Routing}
    (hr : route p layers x = .ok r)
    {i j : Nat} (hi : i < p.edges.length) (hj : j < p.edges.length)
    (hgap : RouteImpl.gapOf p i = RouteImpl.gapOf p j) (hg : RouteImpl.gapOf p i + 1 < layers.length) :
    (((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD i 0) default).tail ≠
     ((r.gaps.getD (RouteImpl.gapOf p j) default).segments.getD (r.segment.getD j 0) default).tail ∨
     ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD i 0) default).head ≠
     ((r.gaps.getD (RouteImpl.gapOf p j) default).segments.getD (r.segment.getD j 0) default).head) ↔
    RouteImpl.segKey p i ≠ RouteImpl.segKey p j :=
  RouteImpl.route_segments_tail_head_ne_iff_segKey_ne hr hi hj hgap hg

theorem forward_midOf_ne_of_segKey_ne {p : Proper} {layers : List (List Nat)}
    {x top heights : List Int} {r : Routing} {slot : Int}
    (hr : route p layers x = .ok r) (hslot : 1 ≤ slot)
    {i j : Nat} (hi : i < p.edges.length) (hj : j < p.edges.length)
    (hgap : RouteImpl.gapOf p i = RouteImpl.gapOf p j) (hg : RouteImpl.gapOf p i + 1 < layers.length)
    (hkey_ne : RouteImpl.segKey p i ≠ RouteImpl.segKey p j)
    (hc : segConflict ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD i 0) default)
                      ((r.gaps.getD (RouteImpl.gapOf p j) default).segments.getD (r.segment.getD j 0) default) = true) :
    RouteImpl.midOf p slot top heights r i ≠ RouteImpl.midOf p slot top heights r j := by
  obtain ⟨hl, _, _, _, _, hgaps, _⟩ := RouteImpl.route_spec hr
  have hgap_len : r.gaps.length = layers.length - 1 := by
    rw [hgaps]
    simp
  have hgap_lt : RouteImpl.gapOf p i < r.gaps.length := by
    rw [hgap_len]
    omega
  have hsegi_lt := RouteImpl.route_segment_lt_gap_segments_length hr hi hg
  have hgj : RouteImpl.gapOf p j + 1 < layers.length := by rwa [← hgap]
  have hsegj_lt := RouteImpl.route_segment_lt_gap_segments_length hr hj hgj
  have hne := (RouteImpl.route_segments_tail_head_ne_iff_segKey_ne hr hi hj hgap hg).mpr hkey_ne
  rw [midOf_eq_reverseRunMid, midOf_eq_reverseRunMid, ← hgap]
  have hsegj_lt' : r.segment.getD j 0 < (r.gaps.getD (RouteImpl.gapOf p i) default).segments.length := by
    rwa [hgap]
  have hne' : ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD i 0) default).tail ≠
              ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD j 0) default).tail ∨
              ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD i 0) default).head ≠
              ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD j 0) default).head := by
    rwa [← hgap] at hne
  have hc' : segConflict ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD i 0) default)
                         ((r.gaps.getD (RouteImpl.gapOf p i) default).segments.getD (r.segment.getD j 0) default) = true := by
    rwa [← hgap] at hc
  exact forward_slots_separate_trunk_coordinates hr hslot hgap_lt hsegi_lt hsegj_lt' hne' hc'

theorem midOf_ne_of_lane_segments {slot : Int} {top heights : List Int} {p : Proper}
    {layers : List (List Nat)} {x : List Int} {reversed : List Bool} {widths : List Int}
    {lr : RouteImpl.LaneRouting}
    (hr : RouteImpl.routeWithLanes slot p layers x reversed widths = .ok lr)
    {e1 e2 : Nat}
    (hgap : RouteImpl.gapOf p e1 = RouteImpl.gapOf p e2)
    (hgap_lt : RouteImpl.gapOf p e1 < lr.routing.gaps.length)
    (hi : lr.routing.segment.getD e1 0 < (lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.length)
    (hj : lr.routing.segment.getD e2 0 < (lr.routing.gaps.getD (RouteImpl.gapOf p e2) default).segments.length)
    (hne : ((lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.getD (lr.routing.segment.getD e1 0) default).tail ≠
           ((lr.routing.gaps.getD (RouteImpl.gapOf p e2) default).segments.getD (lr.routing.segment.getD e2 0) default).tail ∨
           ((lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.getD (lr.routing.segment.getD e1 0) default).head ≠
           ((lr.routing.gaps.getD (RouteImpl.gapOf p e2) default).segments.getD (lr.routing.segment.getD e2 0) default).head)
    (hc : segConflict ((lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.getD (lr.routing.segment.getD e1 0) default)
                      ((lr.routing.gaps.getD (RouteImpl.gapOf p e2) default).segments.getD (lr.routing.segment.getD e2 0) default) = true) :
    RouteImpl.midOf p slot top heights lr.routing e1 ≠
    RouteImpl.midOf p slot top heights lr.routing e2 := by
  rw [midOf_eq_reverseRunMid, midOf_eq_reverseRunMid, ← hgap]
  have hj' : lr.routing.segment.getD e2 0 < (lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.length := by
    rwa [hgap]
  have hne' : ((lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.getD (lr.routing.segment.getD e1 0) default).tail ≠
              ((lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.getD (lr.routing.segment.getD e2 0) default).tail ∨
              ((lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.getD (lr.routing.segment.getD e1 0) default).head ≠
              ((lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.getD (lr.routing.segment.getD e2 0) default).head := by
    rwa [← hgap] at hne
  have hc' : segConflict ((lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.getD (lr.routing.segment.getD e1 0) default)
                         ((lr.routing.gaps.getD (RouteImpl.gapOf p e1) default).segments.getD (lr.routing.segment.getD e2 0) default) = true := by
    rwa [← hgap] at hc
  exact slots_separate_trunk_coordinates_of_indices hr hgap_lt hi hj' hne' hc'

/-- A point lies on the closed axis-aligned segment between `a` and `b`. -/
def onSegment (a b p : Point) : Prop :=
  p = a ∨ p = b ∨
  (a.x = b.x ∧ p.x = a.x ∧ min a.y b.y ≤ p.y ∧ p.y ≤ max a.y b.y) ∨
  (a.y = b.y ∧ p.y = a.y ∧ min a.x b.x ≤ p.x ∧ p.x ≤ max a.x b.x)

theorem onSegment_left (a b : Point) : onSegment a b a := Or.inl rfl
theorem onSegment_right (a b : Point) : onSegment a b b := Or.inr (Or.inl rfl)

theorem onSegment_comm (a b p : Point) : onSegment a b p ↔ onSegment b a p := by
  unfold onSegment
  have hminy : min a.y b.y = min b.y a.y := Int.min_comm a.y b.y
  have hmaxy : max a.y b.y = max b.y a.y := Int.max_comm a.y b.y
  have hminx : min a.x b.x = min b.x a.x := Int.min_comm a.x b.x
  have hmaxx : max a.x b.x = max b.x a.x := Int.max_comm a.x b.x
  constructor
  · rintro (rfl | rfl | ⟨hx, hpx, hy1, hy2⟩ | ⟨hy, hpy, hx1, hx2⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · rw [hminy] at hy1
      rw [hmaxy] at hy2
      exact Or.inr (Or.inr (Or.inl ⟨hx.symm, hpx.trans hx, hy1, hy2⟩))
    · rw [hminx] at hx1
      rw [hmaxx] at hx2
      exact Or.inr (Or.inr (Or.inr ⟨hy.symm, hpy.trans hy, hx1, hx2⟩))
  · rintro (rfl | rfl | ⟨hx, hpx, hy1, hy2⟩ | ⟨hy, hpy, hx1, hx2⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · rw [← hminy] at hy1
      rw [← hmaxy] at hy2
      exact Or.inr (Or.inr (Or.inl ⟨hx.symm, hpx.trans hx, hy1, hy2⟩))
    · rw [← hminx] at hx1
      rw [← hmaxx] at hx2
      exact Or.inr (Or.inr (Or.inr ⟨hy.symm, hpy.trans hy, hx1, hx2⟩))

/-- A point lies on an orthogonal polyline (either as a vertex or along one of its segments). -/
def onPolyline : List Point → Point → Prop
  | [], _ => False
  | [a], p => p = a
  | a :: b :: rest, p => onSegment a b p ∨ onPolyline (b :: rest) p

theorem onPolyline_head (a : Point) (rest : List Point) : onPolyline (a :: rest) a := by
  cases rest with
  | nil => rfl
  | cons b bs => exact Or.inl (Or.inl rfl)

theorem onPolyline_next (a b : Point) (rest : List Point) : onPolyline (a :: b :: rest) b :=
  Or.inl (Or.inr (Or.inl rfl))

theorem mem_onPolyline {pts : List Point} {p : Point} (hp : p ∈ pts) : onPolyline pts p := by
  induction pts with
  | nil => contradiction
  | cons a rest ih =>
    rcases List.mem_cons.mp hp with heq | hmem
    · subst heq
      exact onPolyline_head _ rest
    · cases rest with
      | nil => contradiction
      | cons b bs => exact Or.inr (ih hmem)

theorem onPolyline_append_left {l1 l2 : List Point} {p : Point} (hl1 : l1 ≠ [])
    (h : onPolyline l1 p) : onPolyline (l1 ++ l2) p := by
  induction l1 with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases l2 with
      | nil => exact h
      | cons b bs => exact Or.inl (Or.inl h)
    | cons b bs =>
      rcases show onSegment a b p ∨ onPolyline (b :: bs) p from h with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (ih (by simp) h2)

theorem onPolyline_append_right {l1 l2 : List Point} {p : Point} (hl2 : l2 ≠ [])
    (h : onPolyline l2 p) : onPolyline (l1 ++ l2) p := by
  induction l1 with
  | nil =>
    simp only [List.nil_append]
    exact h
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases l2 with
      | nil => contradiction
      | cons b bs => exact Or.inr h
    | cons b bs => exact Or.inr ih

theorem onPolyline_flatten {pcs : List (List Point)} {pc : List Point} {p : Point}
    (hmem : pc ∈ pcs) (hpc : pc ≠ []) (h : onPolyline pc p) :
    onPolyline pcs.flatten p := by
  induction pcs with
  | nil => contradiction
  | cons c cs ih =>
    rcases List.mem_cons.mp hmem with heq | hmem_cs
    · subst heq
      rw [List.flatten_cons]
      exact onPolyline_append_left hpc h
    · rw [List.flatten_cons]
      have ih_cs := ih hmem_cs
      have hcs : cs.flatten ≠ [] := by
        intro hempty
        rw [hempty] at ih_cs
        exact ih_cs
      exact onPolyline_append_right hcs ih_cs

theorem onSegment_self (q p : Point) : onSegment q q p ↔ p = q := by
  unfold onSegment
  simp only [Int.min_self, Int.max_self]
  constructor
  · rintro (rfl | rfl | ⟨_, hx, hy1, hy2⟩ | ⟨_, hy, hx1, hx2⟩)
    · rfl
    · rfl
    · cases p <;> cases q <;> simp only [Point.mk.injEq] at hx hy1 hy2 ⊢ <;> omega
    · cases p <;> cases q <;> simp only [Point.mk.injEq] at hy hx1 hx2 ⊢ <;> omega
  · rintro rfl
    exact Or.inl rfl

theorem onPolyline_dedupFrom (q : Point) (qs : List Point) (p : Point) :
    onPolyline (q :: dedupFrom q qs) p ↔ onPolyline (q :: qs) p := by
  induction qs generalizing q with
  | nil =>
    simp only [dedupFrom]
  | cons b bs ih =>
    by_cases hq : b = q
    · subst b
      simp only [dedupFrom, ite_true]
      rw [ih q]
      dsimp only [onPolyline]
      rw [onSegment_self]
      constructor
      · intro h
        exact Or.inr h
      · rintro (heq | h)
        · rw [heq]
          exact onPolyline_head q bs
        · exact h
    · simp only [dedupFrom, hq, ite_false]
      dsimp only [onPolyline]
      rw [ih b]

theorem onPolyline_dedup (l : List Point) (p : Point) :
    onPolyline (dedup l) p ↔ onPolyline l p := by
  cases l with
  | nil => rfl
  | cons q qs =>
    simp only [dedup]
    exact onPolyline_dedupFrom q qs p

theorem pieceOf_ne_nil {p : Proper} {slot : Int} {y top heights : List Int}
    {r : Routing} {i : Nat} {pc : List Point}
    (h : pieceOf p slot y top heights r i = .ok pc) : pc ≠ [] := by
  rcases pieceOf_cases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp

theorem pieceOf_trunk_mem {p : Proper} {slot : Int} {y top heights : List Int}
    {r : Routing} {i : Nat} {pc : List Point}
    (h : pieceOf p slot y top heights r i = .ok pc)
    (hne : runOf r i ≠ r.targetX.getD i 0) :
    ⟨runOf r i, midOf p slot top heights r i⟩ ∈ pc := by
  rcases pieceOf_cases h with ⟨_, heq⟩ | ⟨rfl, _⟩
  · exact False.elim (hne heq)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inr (Or.inl True.intro))

theorem pieceOf_onPolyline_trunk_of_ne {p : Proper} {slot : Int} {y top heights : List Int}
    {r : Routing} {i : Nat} {pc : List Point}
    (h : pieceOf p slot y top heights r i = .ok pc)
    (hne : runOf r i ≠ r.targetX.getD i 0) :
    onPolyline pc ⟨runOf r i, midOf p slot top heights r i⟩ := by
  rcases pieceOf_cases h with ⟨_, heq⟩ | ⟨rfl, _⟩
  · exact False.elim (hne heq)
  · dsimp only [onPolyline]
    exact Or.inr (Or.inl (onSegment_right _ _))

theorem pieceOf_onPolyline_trunk {p : Proper} {slot : Int} {y top heights : List Int}
    {r : Routing} {i : Nat} {pc : List Point}
    (h : pieceOf p slot y top heights r i = .ok pc)
    (hbounds : (pieceStart p y r i).y ≤ midOf p slot top heights r i ∧
               midOf p slot top heights r i ≤ (pieceEnd p y r i).y) :
    onPolyline pc ⟨runOf r i, midOf p slot top heights r i⟩ := by
  rcases pieceOf_cases h with ⟨rfl, hrun⟩ | ⟨rfl, _⟩
  · dsimp only [onPolyline]
    apply Or.inr
    apply Or.inl
    unfold onSegment
    apply Or.inr; apply Or.inr; apply Or.inl
    dsimp only [pieceStart, pieceEnd] at hbounds ⊢
    exact ⟨hrun, rfl, by omega, by omega⟩
  · dsimp only [onPolyline]
    exact Or.inr (Or.inl (onSegment_right _ _))

theorem mapOk_mem_of_mem {α β : Type} (f : α → Except LayoutError β) :
    ∀ (l : List α) (ys : List β), mapOk f l = .ok ys → ∀ a ∈ l, ∃ b ∈ ys, f a = .ok b
  | [], ys, h, a, ha => by
    simp only [mapOk, Except.ok.injEq] at h
    subst h
    simp at ha
  | x :: xs, ys, h, a, ha => by
    simp only [mapOk] at h
    split at h
    · simp at h
    · next b hb =>
      split at h
      · simp at h
      · next bs hbs =>
        simp only [Except.ok.injEq] at h
        subst h
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨b, by simp, hb⟩
        · obtain ⟨b', hmem', hf'⟩ := mapOk_mem_of_mem f xs bs hbs a ha
          exact ⟨b', by simp [hmem'], hf'⟩

theorem mapOk_mem_result {α β : Type} (f : α → Except LayoutError β)
    {l : List α} {ys : List β} (h : mapOk f l = .ok ys)
    {a : α} (ha : a ∈ l) {b : β} (hb : f a = .ok b) : b ∈ ys := by
  obtain ⟨b', hmem, hb'⟩ := mapOk_mem_of_mem f l ys h a ha
  rw [hb] at hb'
  cases hb'
  exact hmem

theorem routeOf_original {p : Proper} {slot : Int} {y top heights : List Int}
    {r : Routing} {o : Nat} {rt : EdgeRoute}
    (h : routeOf p slot y top heights r o = .ok rt) : rt.original = o := by
  unfold routeOf at h
  split at h
  · contradiction
  · simp only [Except.ok.injEq] at h
    subst h
    rfl

theorem routePointsWith_mem {slot : Int} {p : Proper} {layers : List (List Nat)}
    {x y top : List Int} {r : Routing} {routes : List EdgeRoute}
    (h : routePointsWith slot p layers x y top r = .ok routes)
    {rt : EdgeRoute} (hrt : rt ∈ routes) :
    rt.original < p.chains.length ∧
      routeOf p slot y top (layers.map (layerHeight p)) r rt.original = .ok rt := by
  unfold routePointsWith at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · obtain ⟨o, ho, hro⟩ := mapOk_mem _ _ routes h rt hrt
      simp only [List.mem_range] at ho
      have hor := routeOf_original hro
      subst hor
      exact ⟨ho, hro⟩

theorem routeOf_onPolyline_of_piece {p : Proper} {slot : Int} {y top heights : List Int}
    {r : Routing} {o : Nat} {rt : EdgeRoute}
    (h : routeOf p slot y top heights r o = .ok rt)
    {i : Nat} (hi : i ∈ edgesOf p o)
    {pc : List Point} (hpc : pieceOf p slot y top heights r i = .ok pc)
    {pt : Point} (hpt : onPolyline pc pt) :
    onPolyline rt.points pt := by
  unfold routeOf at h
  split at h
  · contradiction
  · rename_i pcs hpcs
    simp only [Except.ok.injEq] at h
    subst h
    rw [onPolyline_dedup]
    have hpc_mem := mapOk_mem_result (pieceOf p slot y top heights r) hpcs hi hpc
    exact onPolyline_flatten hpc_mem (pieceOf_ne_nil hpc) hpt

theorem routeOf_onPolyline_trunk {p : Proper} {slot : Int} {y top heights : List Int}
    {r : Routing} {o : Nat} {rt : EdgeRoute}
    (h : routeOf p slot y top heights r o = .ok rt)
    {i : Nat} (hi : i ∈ edgesOf p o)
    {pc : List Point} (hpc : pieceOf p slot y top heights r i = .ok pc)
    (hbounds : (pieceStart p y r i).y ≤ midOf p slot top heights r i ∧
               midOf p slot top heights r i ≤ (pieceEnd p y r i).y) :
    onPolyline rt.points ⟨runOf r i, midOf p slot top heights r i⟩ :=
  routeOf_onPolyline_of_piece h hi hpc (pieceOf_onPolyline_trunk hpc hbounds)

theorem routeOf_onPolyline_trunk_of_ne {p : Proper} {slot : Int} {y top heights : List Int}
    {r : Routing} {o : Nat} {rt : EdgeRoute}
    (h : routeOf p slot y top heights r o = .ok rt)
    {i : Nat} (hi : i ∈ edgesOf p o)
    {pc : List Point} (hpc : pieceOf p slot y top heights r i = .ok pc)
    (hne : runOf r i ≠ r.targetX.getD i 0) :
    onPolyline rt.points ⟨runOf r i, midOf p slot top heights r i⟩ :=
  routeOf_onPolyline_of_piece h hi hpc (pieceOf_onPolyline_trunk_of_ne hpc hne)

theorem routePointsWith_forward_onPolyline_trunk_of_ne {slot : Int} {p : Proper}
    {layers : List (List Nat)} {x y top : List Int} {r : Routing}
    {routes : List EdgeRoute}
    (h : routePointsWith slot p layers x y top r = .ok routes)
    {rt : EdgeRoute} (hrt : rt ∈ routes)
    {i : Nat} (hi : i ∈ edgesOf p rt.original)
    {pc : List Point}
    (hpc : pieceOf p slot y top (layers.map (layerHeight p)) r i = .ok pc)
    (hne : runOf r i ≠ r.targetX.getD i 0) :
    onPolyline rt.points ⟨runOf r i, midOf p slot top (layers.map (layerHeight p)) r i⟩ := by
  obtain ⟨_, he⟩ := routePointsWith_mem h hrt
  exact routeOf_onPolyline_trunk_of_ne he hi hpc hne

theorem routePointsWith_forward_onPolyline_trunk {slot : Int} {p : Proper}
    {layers : List (List Nat)} {x y top : List Int} {r : Routing}
    {routes : List EdgeRoute}
    (h : routePointsWith slot p layers x y top r = .ok routes)
    {rt : EdgeRoute} (hrt : rt ∈ routes)
    {i : Nat} (hi : i ∈ edgesOf p rt.original)
    {pc : List Point}
    (hpc : pieceOf p slot y top (layers.map (layerHeight p)) r i = .ok pc)
    (hbounds : (pieceStart p y r i).y ≤ midOf p slot top (layers.map (layerHeight p)) r i ∧
               midOf p slot top (layers.map (layerHeight p)) r i ≤ (pieceEnd p y r i).y) :
    onPolyline rt.points ⟨runOf r i, midOf p slot top (layers.map (layerHeight p)) r i⟩ := by
  obtain ⟨_, he⟩ := routePointsWith_mem h hrt
  exact routeOf_onPolyline_trunk he hi hpc hbounds

theorem reversedPoints_has_source_trunk (slot : Int) (p : Proper) (y top heights : List Int)
    (r : Routing) (run : ReversedLane) :
    ⟨run.lane, reverseRunMid slot top heights r run.sourceGap run.sourceSegment⟩ ∈
      reversedPoints slot p y top heights r run := by
  dsimp only [reversedPoints]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inr (Or.inr (Or.inl True.intro))

theorem reversedPoints_onPolyline_source_trunk (slot : Int) (p : Proper) (y top heights : List Int)
    (r : Routing) (run : ReversedLane) :
    onPolyline (reversedPoints slot p y top heights r run)
      ⟨run.lane, reverseRunMid slot top heights r run.sourceGap run.sourceSegment⟩ :=
  mem_onPolyline (reversedPoints_has_source_trunk slot p y top heights r run)

theorem reversedPoints_has_target_trunk (slot : Int) (p : Proper) (y top heights : List Int)
    (r : Routing) (run : ReversedLane) :
    ⟨run.lane, reverseRunMid slot top heights r run.targetGap run.targetSegment⟩ ∈
      reversedPoints slot p y top heights r run := by
  dsimp only [reversedPoints]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact Or.inr (Or.inr (Or.inr (Or.inl True.intro)))

theorem reversedPoints_onPolyline_target_trunk (slot : Int) (p : Proper) (y top heights : List Int)
    (r : Routing) (run : ReversedLane) :
    onPolyline (reversedPoints slot p y top heights r run)
      ⟨run.lane, reverseRunMid slot top heights r run.targetGap run.targetSegment⟩ :=
  mem_onPolyline (reversedPoints_has_target_trunk slot p y top heights r run)

theorem laneRouteOf_reversed_onPolyline_source_trunk {slot : Int} {p : Proper}
    {y top heights : List Int} {r : LaneRouting} {o : Nat} {run : ReversedLane} {rt : EdgeRoute}
    (hs : r.runs.find? (fun run => run.original == o) = some run)
    (h : laneRouteOf slot p y top heights r o = .ok rt) :
    onPolyline rt.points ⟨run.lane, reverseRunMid slot top heights r.routing run.sourceGap run.sourceSegment⟩ := by
  unfold laneRouteOf at h
  rw [hs] at h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    rw [onPolyline_dedup]
    exact reversedPoints_onPolyline_source_trunk slot p y top heights r.routing run
  · contradiction

theorem laneRouteOf_reversed_onPolyline_target_trunk {slot : Int} {p : Proper}
    {y top heights : List Int} {r : LaneRouting} {o : Nat} {run : ReversedLane} {rt : EdgeRoute}
    (hs : r.runs.find? (fun run => run.original == o) = some run)
    (h : laneRouteOf slot p y top heights r o = .ok rt) :
    onPolyline rt.points ⟨run.lane, reverseRunMid slot top heights r.routing run.targetGap run.targetSegment⟩ := by
  unfold laneRouteOf at h
  rw [hs] at h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    rw [onPolyline_dedup]
    exact reversedPoints_onPolyline_target_trunk slot p y top heights r.routing run
  · contradiction

theorem routePointsWithLanes_forward_onPolyline_trunk_of_ne {slot : Int} {p : Proper}
    {layers : List (List Nat)} {x y top : List Int} {lr : RouteImpl.LaneRouting}
    {routes : List EdgeRoute}
    (h : routePointsWithLanes slot p layers x y top lr = .ok routes)
    {rt : EdgeRoute} (hrt : rt ∈ routes)
    (hf : lr.runs.find? (fun run => run.original == rt.original) = none)
    {i : Nat} (hi : i ∈ edgesOf p rt.original)
    {pc : List Point}
    (hpc : pieceOf p slot y top (layers.map (layerHeight p)) lr.routing i = .ok pc)
    (hne : runOf lr.routing i ≠ lr.routing.targetX.getD i 0) :
    onPolyline rt.points ⟨runOf lr.routing i, midOf p slot top (layers.map (layerHeight p)) lr.routing i⟩ := by
  obtain ⟨_, he⟩ := routePointsWithLanes_mem h hrt
  unfold laneRouteOf at he
  rw [hf] at he
  dsimp only at he
  exact routeOf_onPolyline_trunk_of_ne he hi hpc hne

theorem routePointsWithLanes_forward_onPolyline_trunk {slot : Int} {p : Proper}
    {layers : List (List Nat)} {x y top : List Int} {lr : RouteImpl.LaneRouting}
    {routes : List EdgeRoute}
    (h : routePointsWithLanes slot p layers x y top lr = .ok routes)
    {rt : EdgeRoute} (hrt : rt ∈ routes)
    (hf : lr.runs.find? (fun run => run.original == rt.original) = none)
    {i : Nat} (hi : i ∈ edgesOf p rt.original)
    {pc : List Point}
    (hpc : pieceOf p slot y top (layers.map (layerHeight p)) lr.routing i = .ok pc)
    (hbounds : (pieceStart p y lr.routing i).y ≤ midOf p slot top (layers.map (layerHeight p)) lr.routing i ∧
               midOf p slot top (layers.map (layerHeight p)) lr.routing i ≤ (pieceEnd p y lr.routing i).y) :
    onPolyline rt.points ⟨runOf lr.routing i, midOf p slot top (layers.map (layerHeight p)) lr.routing i⟩ := by
  obtain ⟨_, he⟩ := routePointsWithLanes_mem h hrt
  unfold laneRouteOf at he
  rw [hf] at he
  dsimp only at he
  exact routeOf_onPolyline_trunk he hi hpc hbounds

theorem routePointsWithLanes_reversed_onPolyline_source_trunk {slot : Int} {p : Proper}
    {layers : List (List Nat)} {x y top : List Int} {lr : RouteImpl.LaneRouting}
    {routes : List EdgeRoute}
    (h : routePointsWithLanes slot p layers x y top lr = .ok routes)
    {rt : EdgeRoute} (hrt : rt ∈ routes) {run : ReversedLane}
    (hs : lr.runs.find? (fun run => run.original == rt.original) = some run) :
    onPolyline rt.points ⟨run.lane, reverseRunMid slot top (layers.map (layerHeight p)) lr.routing run.sourceGap run.sourceSegment⟩ := by
  obtain ⟨_, he⟩ := routePointsWithLanes_mem h hrt
  exact laneRouteOf_reversed_onPolyline_source_trunk hs he

theorem routePointsWithLanes_reversed_onPolyline_target_trunk {slot : Int} {p : Proper}
    {layers : List (List Nat)} {x y top : List Int} {lr : RouteImpl.LaneRouting}
    {routes : List EdgeRoute}
    (h : routePointsWithLanes slot p layers x y top lr = .ok routes)
    {rt : EdgeRoute} (hrt : rt ∈ routes) {run : ReversedLane}
    (hs : lr.runs.find? (fun run => run.original == rt.original) = some run) :
    onPolyline rt.points ⟨run.lane, reverseRunMid slot top (layers.map (layerHeight p)) lr.routing run.targetGap run.targetSegment⟩ := by
  obtain ⟨_, he⟩ := routePointsWithLanes_mem h hrt
  exact laneRouteOf_reversed_onPolyline_target_trunk hs he
end Layered
end Elegant
