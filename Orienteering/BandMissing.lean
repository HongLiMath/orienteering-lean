import Orienteering.BandTables

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks Growth.Completion.Restricted.Series.Loops Transport
variable [DecidableEq V] {q E slots : Nat} {B W : Rat}
    {s : Scales slots (variationFactor q) E}
variable {bs : List (Row V)} {ps : List (List V)} {i j : V} {b : Row V}
variable {extra : Nat}

theorem prize_missing (under : value I ys < value I xs) :
    ∃ z ∈ xs, 0 < I.w z ∧ z ∉ ys := by
  apply Classical.byContradiction
  intro no
  apply Rat.not_le.mpr under
  unfold value
  generalize I.vertices = us
  induction us with
  | nil => exact Rat.le_refl
  | cons v us ih =>
    have nn := I.positive v
    have hit : v ∈ xs → 0 < I.w v → v ∈ ys := fun m pos =>
      Classical.byContradiction fun out => no ⟨v,m,pos,out⟩
    simp only [Orienteering.collect]
    split <;> split <;> grind

theorem Deficit.missed {s : Scales (extra+3) (variationFactor q) E}
    (h : Deficit s I a R x y xs) {w : List V} (m : w ∈ trial s I a R x y)
    (price : Affordable I a R x y xs w) :
    ∃ z ∈ route x y xs, 0 < I.w z ∧ z ∉ route x y w :=
  prize_missing (h.2.2.2 w m price)

/-- This decision concerns a mathematical comparison. It is not run by
the approximation algorithm. -/
theorem Deficit.nonempty {s : Scales (extra+3) (variationFactor q) E}
    (h : Deficit s I a R x y xs) :
    ∃ w ∈ trial s I a R x y, Affordable I a R x y xs w ∧
      ∃ z ∈ route x y xs, 0 < I.w z ∧ z ∉ route x y w := by
  obtain ⟨w,m,p⟩ := h.2.2.1
  exact ⟨w,m,p,h.missed m p⟩

end Orienteering.Discount.Carve.Band
