import Orienteering.CarveCompact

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

def tasks (N M k : Nat) := height N M M k + 6*N + 1

def factor (N M k : Nat) :=
  1 + (32*price N + 8*M*price N + 4*(N*debit N)) + (adjust N (tasks N M k) + endCost N) +
    (N+1)*(2 + 4*(N*debit N))

def ticks (N M k E q : Nat) := spanUnits q * (E * factor N M k)
def rounds (N m : Nat) := 2*N*m+1
def unit (N M k : Nat) (α : Rat) := α / (factor N M k:Rat)

theorem factor_pos (N M k : Nat) : 0 < factor N M k := by unfold factor; omega

theorem unit_eq (N M k : Nat) (α : Rat) :
    (factor N M k:Rat)*unit N M k α = α := by
  rw [unit,Rat.mul_comm]
  exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (factor_pos N M k)))

theorem unit_pos (N M k : Nat) (pos : 0 < α) : 0 < unit N M k α := by
  apply Rat.not_le.mp
  intro le
  have h := Rat.mul_le_mul_of_nonneg_left le (Rat.natCast_nonneg (a := factor N M k))
  rw [unit_eq,Rat.mul_zero] at h
  exact Rat.not_le.mpr pos h

theorem toll {E : Nat} (ep : 0 < E) (R : Rat) : (E:Rat)*Scales.tolerance E R = R := by
  rw [Scales.tolerance,Rat.mul_comm]
  exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr ep))

theorem toll_pos {E : Nat} {R : Rat} (ep : 0 < E) (pos : 0 < R) :
    0 < Scales.tolerance E R := by
  apply Rat.not_le.mp
  intro le
  have h := Rat.mul_le_mul_of_nonneg_left le (Rat.natCast_nonneg (a := E))
  rw [toll ep,Rat.mul_zero] at h
  exact Rat.not_le.mpr pos h

theorem balance (N M k q : Nat) {E : Nat} (ep : 0 < E) (R : Rat) :
    (ticks N M k E q:Rat)*unit N M k (Scales.tolerance E R) = (spanUnits q:Rat)*R := by
  rw [ticks,Rat.natCast_mul,Rat.natCast_mul,Rat.mul_assoc,Rat.mul_assoc,unit_eq,toll ep]

structure Rates (N M k : Nat) (α η : Rat) : Prop where
  nn : 0 ≤ η
  step : η ≤ α
  price : 32*Param.error N η ≤ α
  groups : (M:Rat)*(8*Param.error N η) ≤ α
  vertices : 4*((N:Rat)*Param.charge N η) ≤ α
  change : Mix.rounding N (tasks N M k) η 0 ≤ α
  last : edgeError N η 0 + 8*Param.error N η ≤ α

theorem rates (N M k : Nat) (pos : 0 < α) :
    Rates N M k α (unit N M k α) := by
  let η := unit N M k α
  have nn := Rat.le_of_lt (unit_pos N M k pos)
  have cap (n : Nat) (le : n ≤ factor N M k) : (n:Rat)*η ≤ α := by
    have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) nn
    rwa [unit_eq] at h
  refine ⟨nn,?_,?_,?_,?_,?_,?_⟩
  · have h := cap 1 (factor_pos N M k)
    change 1 * η ≤ α at h
    rwa [Rat.one_mul] at h
  · have h := cap (32*price N) (by unfold factor; omega)
    rw [Rat.natCast_mul,Rat.mul_assoc] at h
    rw [price_eq]
    exact h
  · have h := cap (8*M*price N) (by unfold factor; omega)
    rw [Rat.natCast_mul,Rat.natCast_mul] at h
    rw [price_eq]
    change (M:Rat)*(8*((price N:Rat)*η)) ≤ α
    grind
  · have h := cap (4*(N*debit N)) (by unfold factor; omega)
    rw [Rat.natCast_mul,Rat.natCast_mul,Rat.mul_assoc,Rat.mul_assoc] at h
    rw [debit_eq]
    exact h
  · rw [adjust_eq]; exact cap _ (by unfold factor; omega)
  rw [endCost_eq]; exact cap _ (by unfold factor; omega)

end Precision

end Orienteering.Discount.Carve
