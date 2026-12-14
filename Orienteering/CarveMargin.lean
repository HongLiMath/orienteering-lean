import Orienteering.CarveCharge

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

omit [DecidableEq V] in
theorem number_groups (loc : ∀ j ∈ gs, Local I A Z κ α j) :
    gs.length ≤ (gs.flatMap Group.qs).length := by
  induction gs with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    have pos := List.length_pos_iff.mpr (loc j (.head _)).nonempty
    have := ih fun j m => loc j (.tail _ m)
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    omega

theorem tolerances {E : Nat} {R : Rat} (pos : 0 < R) (ep : 256 ≤ E) :
    2*Scales.tolerance E R ≤ R ∧
    33*Scales.tolerance E R - R/2 ≤ -(R/4) := by
  have h := toll (show 0 < E by omega) R
  have nn := Rat.le_of_lt (toll_pos (show 0 < E by omega) pos)
  have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ep) nn
  change 256*Scales.tolerance E R ≤ _ at le
  have hh : R/2*2 = R := Rat.div_mul_cancel (by decide)
  have q : R/4*4 = R := Rat.div_mul_cancel (by decide)
  grind

omit [DecidableEq V] in
theorem small_fees {cfg : Scheme V} (x y a : V)
    (clock : ((Z.length + cutoff cfg P:Nat):Rat)*t ≤ α)
    (pr : precision I gs η limit p₀ ≤ 2*α) (cheap : total (metric I) links ≤ α)
    (rate : 4*((I.vertices.length:Rat)*Param.charge I.vertices.length η) ≤ α) :
    fees I (onePlan a x y) cfg Z P (oneLayout x y gs links qs)
      zeroSide zeroSide η limit t p₀ ≤ 11*α := by
  rw [fees,links_eq,allowanceAt,groups_eq]
  simp only [onePlan,total]
  grind

omit [DecidableEq V] in
theorem savings {cfg : Scheme V} {R : Rat} {E : Nat} (a : V)
    (pos : 0 < R) (ep : 256 ≤ E) (dist : I.d x y = R)
    (price : fees I (onePlan a x y) cfg Z P (oneLayout x y gs links [(x,y)])
      zeroSide zeroSide η limit t p₀ ≤ 11*Scales.tolerance E R) :
    regular I (onePlan a x y) cfg Z P (oneLayout x y gs links [(x,y)])
      zeroSide zeroSide η limit t p₀ + 22*Scales.tolerance E R ≤ -(R/4) := by
  have eq : (oneLayout x y gs links [(x,y)]).gain I = R := by
    simp only [oneLayout,Layout.gain,Rat.mul_zero,singleton_span,Rat.add_zero,dist]
  have := (tolerances pos ep).2
  rw [regular,eq]
  grind

end Precision

end Orienteering.Discount.Carve
