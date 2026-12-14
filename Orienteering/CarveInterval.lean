import Orienteering.CarveStock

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


namespace WindowData
variable {f : Region V} (w : WindowData f x y xs qs g α κ b n M Z P A gs links walks)
include w

theorem interval {B : Nat} (grid : Mix.Grid f.J A x l r₁ η limit m js)
    (gp : 0 < g) (ratio : κ = (K:Rat)*g)
    (edge : 2*g+4*f.t+2*(b+f.t)+4*(b+f.t) ≤ κ)
    (earn : g ≤ 2*g-2*(b+f.t)-4*(b+f.t))
    (pp : 0 < p₀) (pn : 1 ≤ n)
    (fund : Funded f.J (oneLayout x y gs links qs) η limit α
      (goalAt f.J f.origin (oneLayout x y gs links qs) 0) g B p₀)
    (room : surcharge f.J.vertices.length (stock g f.base B K) (oneLayout x y gs links qs)
      η f.t α κ (2*f.t) ≤ ε) :
    Interval f.J A (onePlan f.origin x y) (stock g f.base B K)
      l r₁ η limit f.t κ α ((cash B K:Rat)*g) 0 ε m n p₀ js
      Z P xs (steps x y xs) (oneLayout x y gs links qs) zeroSide zeroSide walks
        (fun v => f.base v) := by
  have nn : 0 ≤ κ := ratio ▸ Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt gp)
  refine ⟨w.data grid nn pp,pn,Rat.le_trans fund.full (cash_le gp B K),
    w.cover gp ratio edge earn fund,w.area grid.sides.1,?_,?_,?_,w.incl,List.Sublist.refl _,?_⟩
  · rw [groups_eq]; exact w.marked
  · rw [groups_eq]; exact w.service.inside
  · rw [groups_eq]; exact w.service.margin
  intro rows ledger
  exact ⟨2*f.t,early_control grid.sides.1 w.nets.clock (w.ends grid.sides.1) ledger _ _,room⟩

end WindowData

def stockUnits (M U : Nat) := 2*M + 4*U

omit [DecidableEq V] in
theorem stock_units (M U : Nat) (g : Rat) :
    (stockUnits M U:Rat)*g = (M:Rat)*(2*g) + 4*((U:Rat)*g) := by
  simp only [stockUnits,Rat.natCast_add,Rat.natCast_mul]
  grind

theorem WindowData.funded {f : Region V} {U : Nat} {R : Rat}
    (w : WindowData f x y xs [(x,y)] g α κ b n M Z P A gs links walks)
    (dist : f.J.d x y = R) (unit : (U:Rat)*g = R) (gp : 0 ≤ g)
    (price : precision f.J gs η limit p₀ ≤ R)
    (cap : α ≤ R) (cheap : total (metric f.J) links ≤ R) :
    Funded f.J (oneLayout x y gs links [(x,y)]) η limit α
      (goalAt f.J f.origin (oneLayout x y gs links [(x,y)]) 0) g (stockUnits M U) p₀ := by
  have dp : 0 ≤ R := dist ▸ f.J.nonneg x y
  have dy : f.J.d f.origin y - f.J.d f.origin x ≤ R := by
    have := f.J.triangle f.origin x y
    grind
  have nn : 0 ≤ total (metric f.J) links := total_nonneg _ (fun _ _ => f.J.nonneg _ _)
  have mm : 0 ≤ (M:Rat)*(2*g) := Rat.mul_nonneg Rat.natCast_nonneg (by grind)
  have req := w.service.direct
  constructor
  · rw [stock_units,unit,goalAt,movement,links_eq]
    simp only [oneLayout,Layout.width,Layout.start,Layout.gain,Option.getD,Rat.mul_zero,singleton_span,dist,Rat.add_zero]
    have hh : R/2*2 = R := Rat.div_mul_cancel (by decide)
    grind
  · rw [stock_units,unit,directCost,links_eq,groups_eq]; grind
  rw [stock_units,unit,directCost,links_eq,groups_eq]; grind

end Orienteering.Discount.Carve
