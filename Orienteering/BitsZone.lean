import Orienteering.BitsBlocks

namespace Orienteering.Bits

open DP Discount

variable {D b c j k n m : Nat} {x y t : Rat}
  {V E : Type} {es : List E} {ends : E → V × V} {d f w : E → Rat}
  {bs : List (Block V)} {r : Limit} {rs : List Limit}

open Discount.Recovery
variable {I : Instance V} {ps : Prices V} {K : Rat}
  {g : V × V → Rat} {qs us : List (V × V)} {l p : Nat}

open Growth.Param Growth.Completion.Restricted.Series.Loops.Regions.Search.Evaluation
variable [DecidableEq V] {tree : Wood V}
variable {A : V → Bool} {lam L : Rat} {Z : Zone V}

def limitBits (n k p m b c : Nat) :=
  k*n+(1+c) + ((b+1)*m+p) + 1 + 1

omit [DecidableEq V] in
theorem limit_size (prices : ∀ q ∈ bs, Size b q.weight) (sz : bs.length ≤ m)
    (l : Size c L) (len : qs.length ≤ k) (n p : Nat) :
    Size (limitBits n k p m b c) (Zone.limit qs.length n p L bs) := by
  have w := (Size.total prices).mono (Nat.mul_le_mul_left _ sz)
  have a := (Size.index (Nat.mul_le_mul_right n len)).mul (Size.two.mul l)
  have z := a.add (w.div (Size.index (Nat.le_refl p)))
  exact z.add (Size.one 0)

def zoneBits (N n k p b c j : Nat) :=
  growthBits N b j + (b + limitBits n k p (frameRoom N) (growthBits N b j) c + 1)

def zoneCost (I : Instance V) (Z : Zone V) (qs : List (V × V))
    (n p : Nat) (L : Rat) (bs : List (Block V)) :=
  Zone.charged I Z (Zone.limit qs.length n p L bs)

structure FlowInput (b m : Nat) (g : V × V → Rat) (bs : List (Block V)) : Prop where
  size : bs.length ≤ m
  weight : ∀ q ∈ bs, Size b q.weight
  cost : ∀ e, Size b (g e)

theorem Raw.zone (h : Raw b I) (A : V → Bool) (a : Size l lam) (pos : 0 ≤ lam)
    (L₀ : Size c L) (Z : Zone V) (len : qs.length ≤ k) (n p j : Nat) :
    let vs := zoneBlocks I A lam Z qs j
    FlowInput (zoneBits I.vertices.length n k p b c l) (frameRoom I.vertices.length)
      (zoneCost I Z qs n p L vs) vs := by
  obtain ⟨sz,w⟩ := h.blocks A a pos Z qs j
  have hi := limit_size w sz L₀ len n p
  refine ⟨sz,fun q mem => (w q mem).mono (Nat.le_add_right ..),?_⟩
  intro e
  unfold zoneCost Zone.charged
  apply Size.mono _ (Nat.le_add_left _ (growthBits I.vertices.length b l))
  apply (h.dist e.1 e.2).add
  split
  · exact Size.zero _
  · exact hi

end Orienteering.Bits
