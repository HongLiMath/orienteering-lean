import Orienteering.CarveInner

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
omit [DecidableEq V] in
theorem inner_savings {cfg : Scheme V} {R : Rat} {E : Nat} (a : V)
    (want : δ ≤ Transport.span I qs/2 - 33*Scales.tolerance E R)
    (price : fees I (onePlan a x y) cfg Z P (oneLayout x y gs links qs)
      zeroSide zeroSide η limit t p₀ ≤ 11*Scales.tolerance E R) :
    regular I (onePlan a x y) cfg Z P (oneLayout x y gs links qs)
      zeroSide zeroSide η limit t p₀ + 22*Scales.tolerance E R ≤ -δ := by
  have eq : (oneLayout x y gs links qs).gain I = Transport.span I qs := by
    simp only [oneLayout,Layout.gain,Rat.mul_zero,Rat.add_zero]
  rw [regular,eq]
  grind

end Precision

namespace WindowData

variable {f : Region V} {B E : Nat} {R : Rat}

theorem inner_precise
    (w : WindowData f x y xs qs g (Scales.tolerance E R) κ b n M Z P A gs links walks)
    (grid : Mix.Grid f.J A x l r₁ η limit m js) (pn : 1 ≤ n) (gp : 0 < g)
    (ratio : κ = (K:Rat)*g)
    (edge : 2*g+4*f.t+2*(b+f.t)+4*(b+f.t) ≤ κ)
    (earn : g ≤ 2*g-2*(b+f.t)-4*(b+f.t))
    (pos : 0 < R) (ep : 256 ≤ E) (diam : f.J.d x y ≤ (M:Rat)*g) (dist : Transport.span f.J qs ≤ (M:Rat)*g)
    (want : δ ≤ Transport.span f.J qs/2 - 33*Scales.tolerance E R) (unit : (B:Rat)*g = R)
    (cheap : total (metric f.J) links ≤ Scales.tolerance E R)
    (width : κ ≤ Scales.tolerance E R)
    (time : f.t ≤ Scales.tolerance E R)
    (clock : ((Z.length+cutoff (stock g f.base (stockUnits M B) K) P:Nat):Rat)*f.t ≤
      Scales.tolerance E R)
    (rates : Precision.Rates f.J.vertices.length M (4*stockUnits M B) (Scales.tolerance E R) η) :
    let p := Precision.rounds f.J.vertices.length m
    let cfg := stock g f.base (stockUnits M B) K
    let plan := onePlan f.origin x y
    let layout := oneLayout x y gs links qs
    let fee := 22*Scales.tolerance E R
    Interval f.J A plan cfg l r₁ η limit f.t κ (Scales.tolerance E R)
      ((cash (stockUnits M B) K:Rat)*g) 0 fee m n p js Z P xs (steps x y xs)
      layout zeroSide zeroSide walks (fun v => f.base v) ∧
    regular f.J plan cfg Z P layout zeroSide zeroSide η limit f.t p + fee ≤ -δ := by
  have cap := Scales.small_fee (show 0 < E by omega) pos
  have size := w.service.size
  have count : gs.length ≤ M := Nat.le_trans (Precision.number_groups w.service.localJobs) (by omega)
  have price := rates.accurate (I := f.J) rfl count grid.cover
  have ok := w.inner_funded diam dist unit (Rat.le_of_lt gp)
    (Rat.le_trans price (Precision.tolerances pos ep).1) cap (Rat.le_trans cheap cap)
  have pp : 0 < Precision.rounds f.J.vertices.length m := Nat.succ_pos _
  constructor
  · apply w.interval grid gp ratio edge earn pp pn ok
    apply rates.surcharge w.nets.clock time width _ rfl
    rw [Layout.units,groups_eq,links_eq]
    exact size
  exact Precision.inner_savings _ want
    (Precision.small_fees _ _ _ clock price cheap rates.vertices)

end WindowData

end Orienteering.Discount.Carve
