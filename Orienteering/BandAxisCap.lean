import Orienteering.BandAxisDiameter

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

/-- F is a fixed upper bound on the ratio between the thickness of
a boundary and the common additive error. -/
def factor (M F : Nat) := (2*M+1)*3145728*F

omit [DecidableEq V] in
theorem cap_calc {r F : Nat} (size : r ≤ 2*M) (ap : 0 ≤ α) (nn : 0 ≤ β)
    (scale : β ≤ (F:Rat)*α) (N : Nat) :
    ((r:Rat)+1)*(2*((N:Rat)*(12*(131072*β)))) ≤
      ((factor M F*(N+1):Nat):Rat)*α := by
  have add : (r:Rat)+1 ≤ ((2*M+1:Nat):Rat) := by
    have := Rat.natCast_le_natCast.mpr (Nat.succ_le_succ size)
    rwa [Nat.succ_eq_add_one,Nat.succ_eq_add_one,Rat.natCast_add (a := r)] at this
  have h := Rat.mul_le_mul_of_nonneg_right add
    (Rat.mul_nonneg (show (0:Rat) ≤ 2 by decide)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := N))
        (Rat.mul_nonneg (show (0:Rat) ≤ 12 by decide)
          (Rat.mul_nonneg (show (0:Rat) ≤ 131072 by decide) nn))))
  have h₁ := Rat.mul_le_mul_of_nonneg_left scale (Rat.natCast_nonneg (a := (2*M+1)*3145728*N))
  have h₂ := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_left (factor M F) (Nat.le_succ N))) ap
  apply Rat.le_trans h
  apply Rat.le_trans _ h₂
  unfold factor
  rw [Rat.natCast_mul,Rat.natCast_mul] at h₁
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_mul]
  grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
