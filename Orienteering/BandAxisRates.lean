import Orienteering.BandAxisFocusArea

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Calibration
open Carve RouteTable Subdivision
variable {b : V} {R R' γ ε fee : Rat} {c : Parameters} {k k' : Nat}
  {edges marked : Pairs (Node V m)} {parts : List (Part (Node V m))}
  {area : Area I a R} {lo hi : Strip.State V} {o : List V}


def minor (R : Rat) := R/1073741824
def medium (R : Rat) := R/8192
def many : Nat := 134217728
def crowded : Nat := 281474976710656

theorem minor_eq (R : Rat) : minor R * 1073741824 = R :=
  Rat.div_mul_cancel (by decide)
theorem medium_eq (R : Rat) : medium R * 8192 = R :=
  Rat.div_mul_cancel (by decide)

theorem scales (pos : 0 < R) :
    0 < minor R ∧ minor R ≤ medium R ∧ medium R < R := by
  have := minor_eq R
  have := medium_eq R
  grind

theorem price {j w : Nat} {span u r h : Rat} (nn : 0 ≤ β)
    (count : j ≤ 8*w) (share : u ≤ r)
    (pay : (w:Rat)*(4040*β+9*α) + h ≤ span/2) :
    h ≤ span/2 - (j:Rat)*(505*β) - (w:Rat)*(9*α) - u + r := by
  have k := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr count)
    (show 0 ≤ 505*β by grind)
  rw [Rat.natCast_mul] at k
  grind

theorem dispersed {w : Nat} {span : Rat} (pos : 0 < R)
    (le : α ≤ minor R) (gain : (w:Rat)*medium R ≤ span) :
    (w:Rat)*(4040*minor R+9*α) + 7*(span/16) ≤ span/2 := by
  have := minor_eq R
  have := medium_eq R
  have bound : 16*(4040*minor R+9*α) ≤ medium R := by grind
  have k := Rat.mul_le_mul_of_nonneg_left bound (Rat.natCast_nonneg (a := w))
  have two : span/2*2 = span := Rat.div_mul_cancel (by decide)
  have full : span/16*16 = span := Rat.div_mul_cancel (by decide)
  grind

end Calibration

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
