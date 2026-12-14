import Orienteering.LandmarkChop

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}

variable {xs ys zs : List V}

open Growth.Completion (unit credit)
open Batch (pin)
variable {s : Growth.State V} {F : List (Frame V)} {ρ : Rat} {out : Result V}

variable {B δ κ τ : Rat} {q : Trip V} {z₀ : V} {a c : List (Trip V)}


omit [DecidableEq V] in
theorem earned_pair (bs : List (Block V)) (sub : H ⊆ K ++ ps) :
    earned bs H ≤ earned bs K + earned bs ps := by
  have cover (b : Block V) (yes : touches b H) : touches b (K++ps) := by
    obtain ⟨e,m,test⟩ := List.any_eq_true.mp yes
    exact List.any_eq_true.mpr ⟨e,sub m,test⟩
  unfold earned
  rw [← Prune.Path.add_sum]
  apply Prune.Path.compare_sum
  intro b _
  have pos := b.pos
  have c := cover b
  rw [touches_append] at c
  split <;> split <;> split <;> grind

omit [DecidableEq V] in
theorem Chopped.payoff (z : Chopped I Z pins D B ts out) (bs : List (Block V)) :
    Landmark.profit I bs (arcs ts) ≤ Landmark.profit I bs (arcs out.1) +
      Landmark.profit I bs (arcs out.2) + 2*D := by
  have h := earned_pair bs z.cover
  have c := z.cost
  unfold Landmark.profit
  grind

omit [DecidableEq V] in
theorem Chopped.preserves (z : Chopped I Z pins D B ts out)
    (nnD : 0 ≤ D) (scale : 10000*D ≤ B)
    (low : 5000*profit I bs (arcs out.1) ≤ B)
    (long : 10000000*B + total (metric I) (arcs ts) ≤
      1000*(profit I bs (arcs ts) + δ)) :
    10000000*B + total (metric I) (arcs out.2) ≤
      1000*(profit I bs (arcs out.2) + δ) := by
  have lo := z.lo
  have h := z.payoff bs
  have c := z.cost
  grind

omit [DecidableEq V] in
theorem profit_zero (I : Instance V) (bs : List (Block V)) : profit I bs [] = 0 := by
  rw [profit,zero_earned,total]; grind

end Orienteering.Discount.Landmark
