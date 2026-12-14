import Orienteering.CutReach
import Orienteering.ParamVector
import Orienteering.ParamPrices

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


def separates (x y v w : V) (D : Region V) :=
  if D x ↔ D y then (0:Rat) else across v w D

def sepDist (fs : List (Frame V)) (x y v w : V) :=
  prices fs (separates x y v w)

omit [DecidableEq V] in
theorem separates_bounds (x y v w : V) (D : Region V) :
    0 ≤ separates x y v w D ∧ separates x y v w D ≤ across v w D := by
  have := across_bounds v w D
  unfold separates; split <;> grind

theorem sep_self (fs : List (Frame V)) (x y v : V) : sepDist fs x y v v = 0 := by
  have e : separates x y v v = fun _ => 0 := by
    funext D
    simp [separates,across,indicator]
  rw [sepDist,e,prices_zero]

theorem sep_symm (fs : List (Frame V)) (x y v w : V) :
    sepDist fs x y v w = sepDist fs x y w v := by
  have e : separates x y v w = separates x y w v := by
    unfold separates; rw [across_symm v w]
  rw [sepDist,sepDist,e]

theorem sep_triangle (h : History I A lam fs s) (x y v z w : V) :
    sepDist fs x y v w ≤ sepDist fs x y v z + sepDist fs x y z w := by
  unfold sepDist
  rw [← prices_add]
  apply prices_le h
  intro D
  unfold separates
  split
  · grind
  unfold across indicator
  split <;> split <;> split <;> grind

theorem sep_le_dist (h : History I A lam fs s) (x y v w : V) :
    sepDist fs x y v w ≤ I.d v w :=
  Rat.le_trans (prices_le h (fun D => (separates_bounds x y v w D).2)) (h.feasible ..)

/-- Q contains both endpoints and all vertices whose prizes are muted. -/
def marked (p : V → Bool) (x y : V) : Region V := fun z => z = x ∨ z = y ∨ p z = false

omit [DecidableEq V] in
theorem away_free (x y v w : V) (p : V → Bool) : Away p (free (marked p x y) v w) := by
  intro D nz z m
  by_cases k : p z = true
  · exact k
  have t : meets (marked p x y) D := ⟨z,m,.inr (.inr (by grind))⟩
  exact False.elim (nz (if_pos t))

omit [DecidableEq V] in
theorem disjoint_prices (x y v w : V) (p : V → Bool) (D : Region V) :
    separates x y v w D + free (marked p x y) v w D ≤ across v w D := by
  have := (across_bounds v w D).1
  unfold separates free
  split
  · split <;> grind
  · next e =>
    have m : meets (marked p x y) D := by
      by_cases a : D x
      · exact ⟨x,a,.inl rfl⟩
      exact ⟨y,by grind,.inr (.inl rfl)⟩
    rw [if_pos m,Rat.add_zero]
    exact Rat.le_refl

theorem sep_residual (I : Instance V) (p : V → Bool) (fixed : A x = true)
    (pos : 0 ≤ lam) (y : V) :
    Residual I (marked p x y) (sepDist (run (muted I p) A lam).periods x y) (run I A lam).periods := by
  have h := (record (muted I p) A pos).1
  refine ⟨sep_self _ _ _,sep_symm _ _ _,sep_triangle h x y,?_⟩
  intro v w
  have a := survives I fixed pos (free_weights _ v w) (away_free x y v w p)
  have b := prices_le h (disjoint_prices x y v w p)
  rw [prices_add] at b
  have t : prices (run (muted I p) A lam).periods (across v w) ≤ I.d v w := h.feasible v w
  unfold sepDist
  grind

end

end Orienteering.Growth.Cuts
