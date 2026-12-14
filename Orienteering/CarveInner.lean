import Orienteering.CarveLibrary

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

/-- Reversal pairs are needed in the analysis of transportation, but
the list itself uses the requests in the groups and the links. -/
theorem ignore_pair {cfg : Scheme V} (I : Instance V) (A : V → Bool) (a x y : V) (qs : List (V × V))
    (gs : List (Group V)) (links : List (V × V)) (η limit : Rat) (m n p : Nat) (js : List Job) :
    whole I A (onePlan a x y) cfg η limit m n p js (oneLayout x y gs links qs) =
    whole I A (onePlan a x y) cfg η limit m n p js (oneLayout x y gs links [(x,y)]) := by
  rfl

theorem WindowData.inner_funded {f : Region V} {U : Nat} {R : Rat}
    (w : WindowData f x y xs qs g α κ b n M Z P A gs links walks)
    (width : f.J.d x y ≤ (M:Rat)*g) (dist : Transport.span f.J qs ≤ (M:Rat)*g) (unit : (U:Rat)*g = R) (gp : 0 ≤ g)
    (price : precision f.J gs η limit p₀ ≤ R)
    (cap : α ≤ R) (cheap : total (metric f.J) links ≤ R) :
    Funded f.J (oneLayout x y gs links qs) η limit α
      (goalAt f.J f.origin (oneLayout x y gs links qs) 0) g (stockUnits M U) p₀ := by
  have dy : f.J.d f.origin y - f.J.d f.origin x ≤ (M:Rat)*g := by
    have := f.J.triangle f.origin x y
    grind
  have nn : 0 ≤ total (metric f.J) links := total_nonneg _ (fun _ _ => f.J.nonneg _ _)
  have dp := Rat.le_trans nn cheap
  have mm : 0 ≤ (M:Rat)*(2*g) := Rat.mul_nonneg Rat.natCast_nonneg (by grind)
  have req := w.service.direct
  have twice : (M:Rat)*(2*g) = 2*((M:Rat)*g) := by rw [← Rat.mul_assoc,Rat.mul_comm (M:Rat) 2,Rat.mul_assoc]
  constructor
  · rw [stock_units,unit,goalAt,movement,links_eq]
    simp only [oneLayout,Layout.width,Layout.start,Layout.gain,Option.getD,Rat.mul_zero,Rat.add_zero]
    have hh : Transport.span f.J qs/2*2 = Transport.span f.J qs := Rat.div_mul_cancel (by decide)
    grind
  · rw [stock_units,unit,directCost,links_eq,groups_eq]; grind
  rw [stock_units,unit,directCost,links_eq,groups_eq]; grind

end Orienteering.Discount.Carve
