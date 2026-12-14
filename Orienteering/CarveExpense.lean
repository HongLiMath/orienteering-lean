import Orienteering.CarveLibrary
import Orienteering.SeriesFields

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}

open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}

open Prune.Path Param Growth.Completion
variable {a₀ : V} {l r₁ η limit δ ε : Rat} {M p₀ : Nat}
  {links : List (V × V)} {gs : List (Group V)} {walks : Group V → List (V × V)}
  {js : List Job} {s₀ : Growth.State V}

open Growth.Completion.Restricted.Series.Landmarks

namespace Scales
variable {E q d : Nat} {R : Rat} (s : Scales 3 (variationFactor q) E)
    {vs : List V} {finish : V} {i j : Strip.State V} {other : List V}


def outside (R : Rat) := R / 65536
def charge (I : Instance V) (R : Rat) := fieldAllowance I R (outside R)
def required (I : Instance V) (R : Rat) :=
  R/4 + charge I R + (Grid.size I:Rat)*Grid.unit I R

omit [DecidableEq V] in
theorem outside_eq (R : Rat) : outside R * 65536 = R := Rat.div_mul_cancel (by decide)

omit [DecidableEq V] in
theorem exterior_pos (pos : 0 < R) : 0 ≤ outside R ∧ outside R < R := by
  have := outside_eq R
  grind

omit [DecidableEq V] in
theorem charge_estimate (I : Instance V) (pos : 0 < R) :
    0 ≤ charge I R ∧ 0 ≤ required I R ∧ required I R ≤ R/3 := by
  have a := Grid.unit_pos I (Rat.le_of_lt pos)
  have b := Grid.unit_eq I R
  rw [Rat.mul_assoc] at b
  have c := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (show 1 ≤ Grid.size I from Nat.succ_pos _)) a
  change 1 * Grid.unit I R ≤ _ at c
  rw [Rat.one_mul] at c
  have d := outside_eq R
  have e : R/3*3 = R := Rat.div_mul_cancel (by decide)
  have l : R/4*4 = R := Rat.div_mul_cancel (by decide)
  unfold required charge fieldAllowance
  grind

theorem toll_small (ep : 16777216 ≤ E) (pos : 0 < R) :
    33*tolerance E R ≤ outside R/2 ∧ R/3 ≤ R/2 - 33*tolerance E R := by
  have hp : 0 < E := by omega
  have eq := Precision.toll hp R
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ep)
    (Rat.le_of_lt (Precision.toll_pos hp pos))
  change 16777216 * tolerance E R ≤ _ at a
  have h := outside_eq R
  have u : outside R/2*2 = outside R := Rat.div_mul_cancel (by decide)
  have v : R/2*2 = R := Rat.div_mul_cancel (by decide)
  have w : R/3*3 = R := Rat.div_mul_cancel (by decide)
  grind

end Scales

end Orienteering.Discount.Carve
