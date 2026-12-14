import Orienteering.BandCommonAdjacent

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

def both (X Y : List V) := X.filter (fun w => decide (w ∈ Y))

theorem mem_both (X Y : List V) (v : V) :
    v ∈ both X Y ↔ v ∈ X ∧ v ∈ Y := by simp [both]

theorem modular (J : Instance V) (X Y : List V) :
    value J (X++Y) + value J (both X Y) = value J X + value J Y := by
  simp only [Strip.same_value,rewardSet]
  rw [← add_sum,← add_sum]
  apply congr_total
  intro v _
  simp only [List.mem_append,mem_both]
  split <;> split <;> split <;> split <;> grind

/-- A cell meets each retained set but contains no common survivor. -/
def separate (X Y : List V) (D : Prune.Region V) : Rat :=
  if hits (members X) D ∧ hits (members Y) D ∧ ¬ hits (members (both X Y)) D then 1 else 0

theorem cell (X Y : List V) (D : Prune.Region V) :
    met (members (X++Y)) D + met (members (both X Y)) D + separate X Y D =
      met (members X) D + met (members Y) D := by
  have join : hits (members (X++Y)) D ↔ hits (members X) D ∨ hits (members Y) D := by
    simp [hits,members,or_and_right,exists_or]
  have sub : hits (members (both X Y)) D → hits (members X) D ∧ hits (members Y) D := by
    rintro ⟨w,m,h⟩
    exact ⟨⟨w,((mem_both X Y w).mp m).1,h⟩,⟨w,((mem_both X Y w).mp m).2,h⟩⟩
  by_cases a : hits (members X) D <;> by_cases b : hits (members Y) D <;>
    by_cases c : hits (members (both X Y)) D <;>
    simp only [met,separate,join] <;> grind

theorem uncross (fs : List (Frame V)) (X Y : List V) :
    costOn fs (X++Y) + costOn fs (both X Y) + prices fs (separate X Y) =
      costOn fs X + costOn fs Y := by
  unfold costOn
  rw [← Growth.Cuts.prices_add,← Growth.Cuts.prices_add,← Growth.Cuts.prices_add]
  exact congrArg (prices fs) (funext (cell X Y))

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
