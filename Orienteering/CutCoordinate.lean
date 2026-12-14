import Orienteering.CutTimes
import Orienteering.ParamPrices
import Orienteering.Trim

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

open Param Classical
variable {g : Region V → Rat} {η : Rat}

open Prune.Path
noncomputable section
variable {Q : Region V} {D : Region V} {μ : V → V → Rat} {o : Offer V}

variable {v : V} {ρ : Rat}


open Trim

/-- Orient both endpoint chains from x to y. -/
def order (x y v w : V) (D : Region V) :=
  (D x ∧ ¬D y ∧ D v ∧ ¬D w) ∨ (D y ∧ ¬D x ∧ D w ∧ ¬D v)

theorem ordered (h : History I A lam fs s) (x y v w : V) :
    (∀ D, Block fs s D → ¬ order x y w v D) ∨ (∀ D, Block fs s D → ¬ order x y v w D) := by
  by_cases m : ∃ D, Block fs s D ∧ order x y w v D
  · obtain ⟨D,d,ord⟩ := m
    right
    intro E e rev
    have n := h.nested d e
    unfold order at ord rev
    rcases n with le | le | away
    · have := @le x; have := @le y; have := @le v; have := @le w; grind
    · have := @le x; have := @le y; have := @le v; have := @le w; grind
    have := @away x; have := @away y; have := @away v; have := @away w; grind
  exact .inl (fun D d ord => m ⟨D,d,ord⟩)

theorem coordinate_add (h : History I A lam fs s) (no : ∀ D, Block fs s D → ¬order x y w v D) :
    coordinate fs x y v + sepDist fs x y v w = coordinate fs x y w := by
  rw [coordinate,coordinate,sepDist,sepDist,sepDist,← prices_add]
  apply prices_eq_on h
  intro D d
  have avoid := no D d
  by_cases i : D x <;> by_cases j : D y <;> by_cases k : D v <;> by_cases l : D w <;>
    simp [order,separates,across,indicator,i,j,k,l,Rat.add_zero,Rat.zero_add] at avoid ⊢

theorem sep_nonneg (h : History I A lam fs s) (x y v w : V) :
    0 ≤ sepDist fs x y v w := by
  have le := prices_le h (fun D => (separates_bounds x y v w D).1)
  rw [prices_zero] at le
  exact le

theorem coordinate_dist (h : History I A lam fs s) (x y v w : V) :
    gap (coordinate fs x y v) (coordinate fs x y w) = sepDist fs x y v w := by
  have pos := sep_nonneg h x y v w
  unfold gap
  rcases ordered h x y v w with a | a
  · have := coordinate_add h a
    split <;> grind
  have k := coordinate_add h a
  rw [sep_symm] at k
  split <;> grind

end

end Orienteering.Growth.Cuts
