import Orienteering.BandAxisMarkers

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {e : V × V} {q : V → Rat}

variable {P Q : V → Bool} {base : Book V} {ps : List (Part V)}

open Carve.Band.Boundary.Whole.Sweep.Metered Poly

variable {lo hi : Strip.State V} {l r : List V} {φ : V → Bool} {γ : Rat}

variable {D' : List V} {lefts rights : List V} {o : V}

variable {k k' : Nat} {bs ds : Pairs V}

open Carve
variable {fs gs ts hs : Pairs V} {plan₁ : Carve.Plan V}
  {ps₁ ps₂ : List (Part V)} {X Y : V} {i₁ i₂ : Nat}

variable {ds₁ ds₂ : Pairs V} {n₁ n₂ : Nat}


/-- A window may pay the full allowance once. Any additional pieces
with no windows are paid out of one share per vertex. -/
def guaranteed (I : Instance V) (x y : V) (β α : Rat) (ps : List (Part V)) (n : Nat) :=
  Transport.span I (reversals ps)/2 - ((markers x y ps).length:Rat)*(505*β) -
    (windows ps:Rat)*(9*α) - (n:Rat)*shareOf I.vertices.length α

theorem per_piece (ap : 0 ≤ α) (size : 1 ≤ n) (I : Instance V) (x y : V)
    (β : Rat) (ps : List (Part V)) :
    guaranteed I x y β α ps n ≤ netCredit I x y β α ps := by
  have share := share_nn I.vertices.length ap
  have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size) share
  have b : 0 ≤ 9*α := by grind
  have nonneg := Rat.mul_nonneg (Rat.natCast_nonneg (a := windows ps)) b
  unfold guaranteed netCredit allowanceFor
  split
  · grind
  next many =>
    have := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (show 1 ≤ windows ps by omega)) b
    grind

theorem Halves.credit (h : Halves c I a g x u v y fs gs ps n ps₁ ps₂ ds₁ ds₂ n₁ n₂)
    (nn : 0 ≤ β) (α : Rat)
    (nx : x ∉ chain v gs) (ny : y ∉ chain x fs) (l r : Nat) :
    guaranteed I x y β α ps (l+r) ≤
      guaranteed I x u β α ps₁ l + guaranteed I v y β α ps₂ r := by
  have k := (h.keep x y nx ny).length_le
  rw [List.length_append] at k
  have p := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr k)
    (show 0 ≤ 505*β by grind)
  rw [Rat.natCast_add,Rat.add_mul] at p
  unfold guaranteed
  rw [← h.pairs,span_add,← h.count,Rat.natCast_add,Rat.natCast_add,Rat.add_mul,Rat.add_mul]
  grind

theorem single_payment (ap : 0 ≤ α) (I : Instance V) (x : V) (β : Rat) :
    guaranteed I x x β α [] 1 ≤ 0 := by
  have := share_nn I.vertices.length ap
  simp only [guaranteed,markers,reversals,gaps,List.flatMap_nil,List.length_nil,
    Transport.span,total,windows]
  grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
