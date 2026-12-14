import Orienteering.LandmarkChain

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

omit [DecidableEq V]

variable {us vs : List (Trip V)} {pins : List V}

open Growth.Completion (onPath)


theorem paired_count (ts us : List (Trip V)) : (paired ts us).length ≤ ts.length := by
  induction ts generalizing us with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    cases us with
    | nil => exact Nat.zero_le _
    | cons a us => exact Nat.succ_le_succ (ih _)

theorem paired_cost (I : Instance V) (bs : List (Block V)) (same : served ts = served us) :
    let K := arcs ts
    let Y := arcs (paired ts us)
    profit I bs K - expense I bs K (arcs us) ≤ profit I bs Y ∧
      Y.length = K.length + (arcs us).length := by
  have perm := paired_perm same
  dsimp only
  rw [profit_perm I bs perm,← profit_add,perm.length_eq,List.length_append,back_len]
  exact ⟨reverse_profit ..,rfl⟩

theorem tour_cost (I : Instance V) (bs : List (Block V)) (u v : V)
    (perm : (arcs ts).Perm (H++K)) :
    let Y := arcs (tour u v ts)
    profit I bs H - expense I bs H K - I.d u v ≤ profit I bs Y ∧
      Y.length = H.length + K.length + 1 := by
  dsimp only
  rw [tour_arcs,List.length_append,perm.length_eq,List.length_append,
    ← profit_add,← profit_perm I bs perm,I.symm u v]
  exact ⟨closing I bs _ (v,u),rfl⟩

theorem bill_profit (I : Instance V) (bs : List (Block V)) (H : Pairs V) :
    profit I bs H = total (metric I) H - 2*bill I bs [] H := by
  rw [profit,bill,no_use]; grind

theorem return_length (I : Instance V) (u v : V) (ts : List (Trip V)) :
    total (metric I) (arcs (tour u v ts)) = total (metric I) (arcs ts) + I.d u v := by
  rw [tour_arcs,total_append,total,total,I.symm u v]
  simp [metric,Rat.add_zero]

theorem backwards_length (I : Instance V) (K : Pairs V) :
    total (metric I) (backwards K) = total (metric I) K := backwards_sum _ I.symm K

theorem parity_estimate {a b h g f₁ f₂ stress gap first second : Rat}
    (disc : 5*h ≤ 6*g) (cost : a ≤ 7*h+6*stress)
    (combined : f₁+f₂ ≤ stress+g)
    (l : 2*g-h-f₁ ≤ first) (r : 2*g-h-f₂-gap ≤ second) (b₁ : first ≤ b) (b₂ : second ≤ b) :
    a ≤ 28*b+20*stress+14*gap := by
  grind

end Orienteering.Discount.Landmark
