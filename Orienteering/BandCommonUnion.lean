import Orienteering.BandCommonMeet

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep
variable {φ ψ : Prune.Region V → Rat} {C : Rat}
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}
variable {F G : Pairs V} {front back : List V} {goal : Rat}
namespace Common
open Classical
noncomputable section
variable {D : Prune.Region V} {X Y : List V}

def residual (J : Instance V) (fs : List (Frame V)) (l : Rat) (X Z : List V) :=
  costOn fs Z - costOn fs X - l*(value J Z-value J X)

theorem residual_nn (hist : History J A l fs s) (pr : Pruned hist H X)
    (pins : ∀ w, A w = true → w ∈ Y) :
    0 ≤ residual J fs l X Y := by
  unfold residual costOn
  have a := Rebate.reward_growth hist pr pins
  grind

theorem residual_sum (J : Instance V) (fs : List (Frame V)) (l : Rat) (X Y : List V) :
    residual J fs l X (X++Y) + residual J fs l X (both X Y) + prices fs (separate X Y) =
      residual J fs l X Y := by
  unfold residual
  have a := uncross fs X Y
  have b := modular J X Y
  have eq := congrArg (fun z => l*z) b
  dsimp only at eq
  grind

theorem nonneg_sep (hist : History J A l fs s) (X Y : List V) :
    0 ≤ prices fs (separate X Y) := by
  have le : prices fs (fun _ => 0) ≤ prices fs (separate X Y) := Growth.Cuts.prices_le hist
    (by intro D; unfold separate; split <;> grind)
  rwa [Param.prices_zero] at le

theorem joint_bound (J : Instance V) (fixed : A x)
    (pair : Consecutive (rates J A x m) l r) (H G : Pairs V) :
    let fs := (Growth.run J A l).periods
    let X := Growth.Completion.keep J H fs
    let Y := Growth.Completion.keep J G (Growth.run J A r).periods
    let loss := residual J fs l X
    0 ≤ loss (X++Y) ∧ 0 ≤ loss (both X Y) ∧ 0 ≤ prices fs (separate X Y) ∧
      loss (X++Y) + loss (both X Y) + prices fs (separate X Y) ≤ tol J x m := by
  intro fs X Y loss
  have hl := (record J A (nonneg_rates J A x (ends pair).1)).1
  have hr := (record J A (nonneg_rates J A x (ends pair).2)).1
  have left := pruned hl H
  have right := pruned hr G
  refine ⟨residual_nn hl left (fun _ h => List.mem_append.mpr (.inl (left.fixed h))),
    residual_nn hl left (fun w h => (mem_both X Y w).mpr ⟨left.fixed h,right.fixed h⟩),
    nonneg_sep hl X Y,?_⟩
  unfold loss
  rw [residual_sum,residual]
  have ub := (bracket_cost J fixed pair H G).2
  exact (show ∀ a b c : Rat, a ≤ b+c → a-b ≤ c by intros; grind) _ _ _ ub

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
