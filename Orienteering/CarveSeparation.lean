import Orienteering.CarveCoarse

namespace Orienteering.Discount.Carve

open DP Growth
variable {V : Type} {I : Instance V} {D L K n : Nat} {h g r α κ : Rat} {xs : List V}
  {cs bs : List (List V)} {c : List V} {ts us : List (Trip V)} {x y z : V} {a b : Trip V}
  {es ds : List (V × V)} {qs : List (V × V)} {pieces : List (List (Trip V))}

open Growth.Completion.Restricted.Series
variable [DecidableEq V] {m : Nat} {Z : List V} {A : V → Bool} {j : Group V}


open Loops Growth.Cuts Refine Reserve
variable {t lam b : Rat} {S P : List V} {mask : V → Bool} {u v : V}


open Prune.Path

omit [DecidableEq V] in
theorem early_edge {q : Growth.State V} (join : q.rep x = q.rep y) (c : Block V) :
    c.weight * crosses c (x,y) ≤ total (fun v => chargedAt (Divides q) v c) [x,y] := by
  have := c.pos
  by_cases eq : c.mask x = c.mask y
  · simp only [crosses,if_pos eq,total,chargedAt]
    split <;> split <;> grind
  have divides : Divides q c := ⟨x,y,join,eq⟩
  simp only [crosses,if_neg eq,total,chargedAt,divides,true_and]
  split <;> split <;> grind

theorem early_price (pos : 0 ≤ lam) (nn : 0 ≤ t)
    (join : (sample I A lam t).rep x = (sample I A lam t).rep y) :
    prices (Growth.run I A lam).periods (across x y) ≤ 2*t := by
  have eq := incremental_price (record I A pos).1 x y
  rw [← eq]
  have h := Growth.Completion.early_cost I A pos nn [x,y]
  exact Rat.le_trans (compare_sum _ _ _ (fun b _ => early_edge join b)) h

theorem early_control (pos : 0 ≤ lam) (nn : 0 ≤ t)
    (join : (sample I A lam t).rep x = (sample I A lam t).rep y)
    {rows : V → List (Prune.Atom V)}
    (lg : Ledger I A lam (Growth.run I A lam).periods (Growth.run I A lam).last rows)
    (zs : List V) (es : List (V × V)) :
    Prune.Path.Control I.d (I.vertices.flatMap rows) x y zs es (2*t) := by
  left
  have eq : total (separation x y) (I.vertices.flatMap rows) =
      prices (Growth.run I A lam).periods (across x y) := lg.measure (across x y)
  rw [eq]
  exact early_price pos nn join

end Orienteering.Discount.Carve
