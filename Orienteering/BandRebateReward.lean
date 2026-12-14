import Orienteering.BandRebateRoute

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

/-- The left pruned set minimizes this price-minus-prize comparison.
The second set may have been chosen using the next row. -/
theorem reward_growth (hist : History J A l fs s) (pr : Pruned hist H xs)
    (fixed : ∀ w, A w = true → w ∈ ys) :
    l*(value J ys-value J xs) ≤
      prices fs (met (members ys)) - prices fs (met (members xs)) := by
  obtain ⟨rows,lg⟩ := hist.ledger
  have pay := ordinary_payment (F:=members xs) (lg.allocation hist (X:=members ys) fixed) (by
    intro w
    by_cases m : members xs w
    · exact .inl m
    exact .inr (.inl (pr.all.cover trivial m)))
  rw [lg.met_eq,lg.met_eq]
  rw [Strip.same_value,Strip.same_value]
  simp only [Rat.mul_zero,Rat.add_zero] at pay
  unfold members at pay ⊢
  grind

/-- A cell is unpaid here only if it touches the selected lower set
but neither the old survivors nor the enlarged virtual path. -/
def uncovered (old : List V) (F : Pairs V) (ys : List V) (D : Prune.Region V) : Rat :=
  if hits (members ys) D ∧ ¬ hits (members old) D ∧ ¬ hits (onPath F) D then 1 else 0

omit [DecidableEq V] in
theorem extend_met (pins : anchors ⊆ xs) (old : ∀ w, onPath H w → w ∈ xs)
    (add : ∀ w, onPath H w → onPath F w) (ys : List V) (D : Prune.Region V) :
    met (members (xs++ys)) D + unit H anchors D ≤
      met (members xs) D + unit F anchors D + uncovered xs F ys D := by
  have both : hits (members (xs++ys)) D ↔ hits (members xs) D ∨ hits (members ys) D := by
    simp [hits,members,or_and_right,exists_or]
  have a : hits (members anchors) D → hits (members xs) D := by
    rintro ⟨w,m,t⟩; exact ⟨w,pins m,t⟩
  have b : hits (onPath H) D → hits (members xs) D ∧ hits (onPath F) D := by
    rintro ⟨w,m,t⟩; exact ⟨⟨w,old _ m,t⟩,⟨w,add _ m,t⟩⟩
  unfold met unit uncovered Growth.Completion.credit
  simp only [both]
  by_cases k : hits (members xs) D
  · by_cases j : hits (onPath H) D
    · have t := (b j).2
      simp [k,j,t] <;> grind
    simp [k,j]
    split <;> grind
  have no : ¬ hits (members anchors) D := fun h => k (a h)
  have oldNo : ¬ hits (onPath H) D := fun h => k (b h).1
  by_cases c : hits (onPath F) D <;> by_cases e : hits (members ys) D <;>
    simp [k,c,e,no,oldNo] <;> grind

end
end Rebate
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
