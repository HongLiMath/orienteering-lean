import Orienteering.CutActions

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

theorem compare_on (end1 : Closed S b) (end2 : Closed S c)
    (small : Course I A n s t b) (large : Course I A m q t c)
    (init : Local I S s q) : Local I S b c := by
  suffices aux : ∀ k : Nat, ∀ {n m : Nat} {s q b c : State V} {t : Rat},
      Course I A n s t b → Course I A m q t c → Local I S s q →
      Closed S b → Closed S c → n+m ≤ k → Local I S b c from aux (n+m) small large init end1 end2 (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro n m s q b c t sm lg h e₁ e₂ fuel
    have cs := earlier sm e₁
    have cq := earlier lg e₂
    cases sm with
    | more => omega
    | finish p =>
      cases lg with
      | more => omega
      | finish r => exact h.during cq p r
  | succ k ih =>
    intro n m s q b c t sm lg h e₁ e₂ fuel
    have cs := earlier sm e₁
    have cq := earlier lg e₂
    cases sm with
    | finish p clean =>
      cases lg with
      | finish r => exact h.during cq p r
      | more r le move tail =>
        have atTime := h.during cq (p.front r.nonneg le) r
        have after := atTime.large cq r.last move (earlier tail e₂)
        exact ih (remaining_finish p clean r.nonneg le) tail after e₁ e₂ (by omega)
    | more p ple smallMove smallTail =>
      cases lg with
      | finish r clean =>
        have atTime := h.during cq p (r.front p.nonneg ple)
        have after := atTime.small cs cq p.last (r.sound p.nonneg ple) (r.ready clean p.nonneg ple) smallMove (earlier smallTail e₁)
        exact ih smallTail (remaining_finish r clean p.nonneg ple) after e₁ e₂ (by omega)
      | more r rle largeMove largeTail =>
        rename_i i d first j e second
        by_cases prior : e ≤ d
        · have atTime := h.during cq (p.front r.nonneg prior) r
          have after := atTime.large cq r.last largeMove (earlier largeTail e₂)
          exact ih (remaining_more p ple smallMove smallTail r.nonneg prior)
            largeTail after e₁ e₂ (by omega)
        · have le : d ≤ e := by grind
          have atTime := h.during cq p (r.front p.nonneg le)
          have after := atTime.small cs cq p.last (r.sound p.nonneg le) (r.clear p.nonneg (by grind)) smallMove (earlier smallTail e₁)
          exact ih smallTail (remaining_more r rle largeMove largeTail p.nonneg le)
            after e₁ e₂ (by omega)

end Orienteering.Growth.Cuts
