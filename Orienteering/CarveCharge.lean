import Orienteering.CarvePrecision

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


namespace Precision
open Accuracy
variable {N U B Q : Nat}

theorem round_add (N n : Nat) (η t : Rat) :
    Mix.rounding N n η t = Mix.rounding N n η 0 + 16*t := by
  unfold Mix.rounding Mix.allowance; grind

variable {k : Nat} {cfg : Scheme V} {layout : Layout V}
    (rates : Rates N M k α η)

include rates in
theorem Rates.high {i : Nat} (le : i ≤ tasks N M k) (start : 0 ≤ t) (time : t ≤ α)
    {z : Rat} (amount : z ≤ α) (width : κ ≤ α) : extra N i η t z κ ≤ 17*α := by
  have nn := rates.nn
  have pos := Rat.le_trans start time
  have c := rates.change
  have last := rates.last
  have h := rounding_mono le N nn t
  rw [round_add N (tasks N M k)] at h
  rw [Restricted.Series.extra]
  apply top_le
  · grind
  · grind
  unfold edgeError at *
  grind

include rates in
omit [DecidableEq V] in
theorem Rates.surcharge (clock : 0 ≤ t) (time : t ≤ α) (width : κ ≤ α)
    (size : layout.units + layout.transitions.length ≤ M) (sk : cfg.small = k) :
    Loops.surcharge N cfg layout η t α κ (2*t) ≤ 22*α := by
  have cost : tall N layout cfg + 6*N + 1 ≤ tasks N M k := by
    have units := Nat.mul_le_mul_right N (show layout.units ≤ M by omega)
    rw [tasks,tall,sk,height,height]
    omega
  have a := rates.high cost clock time Rat.le_refl width
  have b := rates.high cost clock time width width
  have := rates.price
  rw [Loops.surcharge,overhead,Restricted.Series.upper]
  split <;> grind

theorem round_cost (nn : 0 ≤ η) (le : limit ≤ (m:Rat)*η) (N : Nat) :
    2*((N:Rat)*limit/(rounds N m:Rat)) ≤ η := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (show 0 < rounds N m from Nat.succ_pos _))
  rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr
    (show 0 < rounds N m from Nat.succ_pos _)))]
  have := Rat.mul_le_mul_of_nonneg_left le (Rat.natCast_nonneg (a := N))
  simp only [rounds,Rat.natCast_add,Rat.natCast_mul]
  grind

include rates in
omit [DecidableEq V] in
theorem Rates.accurate (eq : I.vertices.length = N) (h : gs.length ≤ M)
    (le : limit ≤ (m:Rat)*η) : precision I gs η limit (rounds N m) ≤ 2*α := by
  rw [precision,eq]
  have a := round_cost rates.nn le N
  have b := rates.groups
  have := rates.step
  have nn := error_pos N rates.nn
  have g := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h)
    (show 0 ≤ 8*Param.error N η by grind)
  grind

end Precision

end Orienteering.Discount.Carve
