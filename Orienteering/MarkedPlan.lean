import Orienteering.MarkedRules
import Orienteering.GapChordWalk

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

/-- The input needed for one call to the gap algorithm. The comparison
walk and all numerical tolerances are absent. -/
structure Plan (V : Type) where
  H : Pairs V
  gaps : List (Discount.Gap.Slot V)
  allowed : V × V → Bool
  n : Nat
  a : V
  x : V
  y : V
  i : Nat
  j : Nat

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}

def Plan.path (b : Plan V) (I : Instance V) (es : Pairs V) :=
  Discount.Gap.walk I b.allowed b.n b.x b.y b.H es b.gaps

def Plan.choose (b : Plan V) (I : Instance V) (xs : List V) (es : Pairs V) :=
  let ordinary := b.path I es
  let other := Discount.Gap.viaChord I b.x b.y b.H es
  if 0 < b.gaps.length ∧ value I xs ≤ reward I b.x b.y other ∧
      (value I xs ≤ reward I b.x b.y ordinary →
        length I b.x b.y other ≤ length I b.x b.y ordinary) then other
  else ordinary

theorem Plan.usual (b : Plan V) (I : Instance V) (xs : List V) (es : Pairs V)
    (ok : value I xs ≤ reward I b.x b.y (b.path I es)) :
    value I xs ≤ reward I b.x b.y (b.choose I xs es) ∧
    length I b.x b.y (b.choose I xs es) ≤ length I b.x b.y (b.path I es) := by
  unfold choose
  dsimp only
  split
  · next h => exact ⟨h.2.1,h.2.2 ok⟩
  exact ⟨ok,Rat.le_refl⟩

theorem Plan.alternative (b : Plan V) (I : Instance V) (xs : List V) (es : Pairs V)
    (live : 0 < b.gaps.length)
    (ok : value I xs ≤ reward I b.x b.y (Discount.Gap.viaChord I b.x b.y b.H es)) :
    value I xs ≤ reward I b.x b.y (b.choose I xs es) ∧
    length I b.x b.y (b.choose I xs es) ≤
      length I b.x b.y (Discount.Gap.viaChord I b.x b.y b.H es) := by
  unfold choose
  dsimp only
  split
  · exact ⟨ok,Rat.le_refl⟩
  grind

def Plan.offer (b : Plan V) (I : Instance V) (xs : List V) (es : Pairs V) : DP.Arc V :=
  let z := b.choose I xs es
  let paid := value I xs
  let got := reward I b.x b.y z
  ⟨b.i,b.j,b.x :: z,if paid ≤ got then paid else got,
    length I b.x b.y z + I.d b.a b.x - I.d b.a b.y,0⟩

theorem Plan.valid (b : Plan V) (I : Instance V) (xs : List V) (es : Pairs V) :
    (b.offer I xs es).credit ≤ value I ((b.offer I xs es).emit ++ [b.y]) := by
  change (if value I xs ≤ reward I b.x b.y (b.choose I xs es) then value I xs else reward I b.x b.y (b.choose I xs es)) ≤
    reward I b.x b.y (b.choose I xs es)
  split <;> grind

theorem Plan.size (b : Plan V) (I : Instance V) (xs : List V) (es : Pairs V) :
    (b.offer I xs es).emit.length ≤
      2*(b.H.length + es.length*(b.n+2) + 2*b.gaps.length) + 1 := by
  have ub := Discount.Gap.size_bound I b.allowed b.n b.H es b.gaps
  have walk := (Discount.Euler.walk_size b.x b.y
    (Discount.Gap.corrected I b.allowed b.n b.H es b.gaps)).1
  have ch := Discount.Gap.joined_size I b.x b.y b.H es
  have hn : 0 ≤ es.length*b.n := Nat.zero_le _
  have eq := Nat.mul_add es.length b.n 2
  simp only [Plan.offer,List.length_cons,Plan.choose,Plan.path,Discount.Gap.walk]
  split <;> omega

structure Suitable (I : Instance V) (A : V → Bool) (b : Plan V) (β W : Rat)
    (L R : Discount.Gap.Slot V → Rat) : Prop where
  fixed : A b.x = true
  pins : ∀ g ∈ b.gaps, A g.l ∧ A g.r
  expand : ∀ e, Discount.Gap.Realizable I b.allowed b.n e
  /-- A local metric may have different distances to the origin after
  edges are removed. Use the same potential for every realization of
  this layout and account once for its endpoint increment. -/
  witness : ∃ (p : V → Rat) (U : Rat) (F G : Discount.Gap.Slot V → Rat),
    Discount.Gap.Pattern p b.x b.y b.gaps b.H U ∧
    (∀ ds, (∀ a ∈ ds, b.allowed a) → Discount.Gap.Geometry I b.H ds p β F G b.gaps) ∧
    U + total F b.gaps + total G b.gaps + (I.d b.a b.y - I.d b.a b.x) - (p b.y - p b.x)
      ≤ W + total L b.gaps + total R b.gaps

def Plan.change (b : Plan V) (I : Instance V) (W : Rat) (L R : Discount.Gap.Slot V → Rat) :=
  total (Discount.metric I) b.H + W + total L b.gaps + total R b.gaps

theorem Suitable.price (suit : Suitable I A b β W L R)
    (pins : ∀ ⦃v⦄, A v = true → v ∈ xs) (span : Discount.Gap.Spans G xs (b.H ++ es)) :
    (b.offer I xs es).credit = rewardSet I (members xs) ∧
    (b.offer I xs es).cost ≤ 2*cost I es - 2*(I.d b.a b.y - I.d b.a b.x) + b.change I W L R := by
  obtain ⟨p,U,F,K,layout,geo,shift⟩ := suit.witness
  obtain ⟨sub,le⟩ := Discount.Gap.gaps span (pins suit.fixed)
    (fun g m => ⟨pins (suit.pins g m).1,pins (suit.pins g m).2⟩)
    layout (fun e _ => suit.expand e) geo
  obtain ⟨eq,shorter⟩ := b.usual I xs es (value_mono _ (fun _ m => sub m))
  constructor
  · simp only [Plan.offer,if_pos eq]
    exact Strip.same_value I xs
  change length I b.x b.y (b.choose I xs es) + I.d b.a b.x - I.d b.a b.y ≤ _
  change length I b.x b.y (b.path I es) + _ ≤
    2*cost I es + total (Discount.metric I) b.H + U + total F b.gaps + total K b.gaps at le
  unfold Plan.change
  grind


/-- Forest completion uses only the price of the resulting walk.
The same proof can therefore accommodate both realizations. -/
structure Priced (I : Instance V) [DecidableEq V] (A : V → Bool) (b : Plan V) (β W : Rat)
    (L R : Discount.Gap.Slot V → Rat) : Prop where
  fixed : A b.x = true
  price : ∀ {xs : List V} {es : Pairs V} {G : Prune.Graph V},
    (∀ ⦃v⦄, A v = true → v ∈ xs) → Discount.Gap.Spans G xs (b.H ++ es) →
    (b.offer I xs es).credit = rewardSet I (members xs) ∧
    (b.offer I xs es).cost ≤ 2*cost I es - 2*(I.d b.a b.y - I.d b.a b.x) + b.change I W L R

theorem Suitable.priced (suit : Suitable I A b β W L R) :
    Priced I A b β W L R := by
  refine ⟨suit.fixed,?_⟩
  intro xs es G pins span
  exact suit.price pins span

theorem small_price {δ : Rat} (start : A b.x) (finish : A b.y) (gap : 0 < b.gaps.length)
    (net : ∀ v, total (Discount.divergence v) b.H = 0)
    (nn : 0 ≤ δ) (small : ∀ u v, onPath b.H u → onPath b.H v → I.d u v ≤ δ)
    (enough : 2*δ ≤ W + total L b.gaps + total R b.gaps) :
    Priced I A b β W L R := by
  refine ⟨start,?_⟩
  intro xs es G pins span
  obtain ⟨cover,le⟩ := Discount.Gap.viaChord_spec span (pins start) (pins finish) net nn small
  obtain ⟨gain,ln⟩ := b.alternative I xs es gap (value_mono _ (fun _ m => cover m))
  constructor
  · simp only [Plan.offer,if_pos gain]
    exact Strip.same_value I xs
  have lip := I.triangle b.a b.x b.y
  change length I b.x b.y (b.choose I xs es) + I.d b.a b.x - I.d b.a b.y ≤ _
  change length I b.x b.y (Discount.Gap.viaChord I b.x b.y b.H es) + _ ≤
    2*cost I es + total (Discount.metric I) b.H + 2*δ at le
  unfold Plan.change
  grind

end Orienteering.Growth.Completion
