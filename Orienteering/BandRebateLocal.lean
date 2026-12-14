import Orienteering.BandRebateLeaf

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
namespace Rebate
open Classical
noncomputable section
variable {D : Prune.Region V} {d : List V × V}

def positive (g : Prune.Region V → Rat) (D : Prune.Region V) : Rat :=
  if g D ≤ 0 then 0 else g D

def negative (g : Prune.Region V → Rat) (D : Prune.Region V) : Rat :=
  if g D ≤ 0 then -(g D) else 0

theorem balance (fs : List (Frame V)) (g : Prune.Region V → Rat) :
    prices fs g + prices fs (negative g) = prices fs (positive g) := by
  rw [← Growth.Cuts.prices_add]
  apply congrArg (prices fs)
  funext D
  unfold positive negative
  split <;> grind

omit [DecidableEq V] in
theorem positive_support (h : 0 < positive (signed H es anchors z v) D) :
    (¬ introduced H es anchors D ∧
      (0 < Prune.Path.count D es ∨ 0 < across z v D)) ∨
    (introduced H es anchors D ∧ 2 < Prune.Path.count D es ∧
      (4 < Prune.Path.count D es ∨ 0 < across z v D)) := by
  unfold positive at h
  split at h
  · grind
  rw [signed,net,first] at h
  have ub := (Growth.Cuts.across_bounds z v D).2
  split at h <;> grind

/-- Separate useful slack from the part still to be charged, keeping
both in the actual price history. -/
theorem local_balance (J : Instance V) (fs : List (Frame V)) (H C : Pairs V)
    (anchors : List V) (z v : V) :
    let g := signed H C anchors z v
    localCost J fs H C anchors z v + prices fs (negative g) =
      total (gap J fs) C + prices fs (positive g) := by
  intro g
  rw [localCost,Rat.add_assoc,balance]

theorem tight_bound (hist : History J A l fs s)
    (actual : ∀ e ∈ es, (graph fs).edge e.1 e.2)
    (ok : ∀ D, Growth.Block fs s D → signed H es anchors z v D ≤ 0) :
    localCost J fs H es anchors z v ≤ 0 := by
  have le := Growth.Cuts.prices_le_on (g:=signed H es anchors z v)
    (k:=fun _ => 0) hist ok
  rw [Param.prices_zero] at le
  have eq := gap_sum J fs es
  rw [hist.price_length actual] at eq
  unfold localCost metric at *
  grind

end
end Rebate
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
