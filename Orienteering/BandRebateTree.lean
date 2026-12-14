import Orienteering.BandRebateLocal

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

/-- A retained cell has already paid for the old real forest. Only cells
still missed by the augmented virtual paths can cause a loss when we
offset the price of traversing the real edges twice. -/
def missed (F : Pairs V) (anchors xs : List V) (D : Prune.Region V) : Rat :=
  if hits (members xs) D ∧ ¬ hits (members anchors) D ∧ ¬ hits (onPath F) D then 1 else 0

omit [DecidableEq V] in
theorem cell_bound (F : Pairs V) (anchors xs : List V) (D : Prune.Region V) :
    met (members xs) D ≤ met (members anchors) D + unit F anchors D +
      missed F anchors xs D := by
  unfold met unit missed Growth.Completion.credit
  split <;> split <;> split <;> split <;> grind

theorem retained_bound (hist : History J A l fs s) (F : Pairs V) (anchors xs : List V) :
    prices fs (met (members xs)) ≤ prices fs (met (members anchors)) +
      prices fs (unit F anchors) + prices fs (missed F anchors xs) := by
  rw [← Growth.Cuts.prices_add,← Growth.Cuts.prices_add]
  exact Growth.Cuts.prices_le hist (cell_bound F anchors xs)

theorem forest_offset (hist : History J A l fs s) (pr : Pruned hist H xs)
    (fixed : A x) (span : ∀ w, s.rep w = s.rep x)
    (paths : Anchored J A H anchors) (links : Pivot.Links J A H anchors φ c)
    (C : Pairs V) :
    charge J fs anchors (H++C) - charge J fs anchors H ≤
      total (metric J) C - 2*Growth.cost J (real J H fs xs) +
      4*prices fs (missed (H++C) anchors xs) + 2*c := by
  have base := Pivot.base_cost pr fixed span paths links
  have bound := retained_bound hist (H++C) anchors xs
  unfold charge
  rw [total_append]
  grind

theorem no_miss (fs : List (Frame V))
    (incl : ∀ w ∈ xs, w ∈ anchors ∨ onPath F w) :
    prices fs (missed F anchors xs) = 0 := by
  have eq : missed F anchors xs = fun _ => 0 := by
    funext D
    apply if_neg
    rintro ⟨⟨w,m,hit⟩,none,free⟩
    rcases incl w m with old|new
    · exact none ⟨w,old,hit⟩
    exact free ⟨w,new,hit⟩
  rw [eq,Param.prices_zero]

end
end Rebate
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
