import Orienteering.CutClock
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

variable {v : V} {ρ : Rat}


theorem prices_eq_on {k : Region V → Rat} (h : History I A lam fs s)
    (eq : ∀ D, Block fs s D → g D = k D) : prices fs g = prices fs k := by
  obtain ⟨rows,lg⟩ := h.ledger
  rw [← lg.measure,← lg.measure]
  apply congr_total
  intro a m
  obtain ⟨v,_,r⟩ := List.mem_flatMap.mp m
  rw [eq _ (lg.valid v a r).1]

theorem full_time (h : History I A lam fs s)
    (avoid : ∀ D, Block fs s D → D x → ¬D y → ¬D v) :
    firstTime fs x y v = meetTime fs x y := by
  apply prices_eq_on h
  intro D d
  have := avoid D d
  unfold priorTo
  split <;> split <;> grind

theorem first_bound (h : History I A lam fs s) (x y v : V) :
    firstTime fs x y v ≤ meetTime fs x y := by
  apply prices_le h
  intro D
  unfold priorTo
  split <;> split <;> grind

theorem first_either (h : History I A lam fs s) (x y v : V) :
    firstTime fs x y v = meetTime fs x y ∨ firstTime fs y x v = meetTime fs y x := by
  by_cases hit : ∃ D, Block fs s D ∧ D x ∧ ¬D y ∧ D v
  · obtain ⟨D,d,dx,dy,dv⟩ := hit
    right
    apply full_time h
    intro E e ey ex ev
    rcases h.nested d e with sub | sub | apart
    · exact ex (sub dx)
    · exact dy (sub ey)
    exact apart dv ev
  left
  exact full_time h (fun D d dx dy dv => hit ⟨D,d,dx,dy,dv⟩)

/-- Distance to the left endpoint in the separating cuts. -/
def coordinate (fs : List (Frame V)) (x y v : V) := sepDist fs x y x v

theorem first_formula (h : History I A lam fs s) (a : A x = true) (b : A y = true) (v : V) :
    coordinate fs x y v = firstTime fs x y v + meetTime fs x y - firstTime fs y x v := by
  have e : (fun D => separates x y x v D + priorTo y x v D) =
      (fun D => priorTo x y v D + priorTo y x x D) := by
    funext D
    by_cases i : D x <;> by_cases j : D y <;> by_cases k : D v <;>
      simp [separates,across,indicator,priorTo,i,j,k,Rat.add_zero,Rat.zero_add]
  have u := congrArg (prices fs) e
  rw [prices_add,prices_add] at u
  rw [meet_symm h a b]
  unfold coordinate sepDist meetTime firstTime
  grind

theorem flip (fs : List (Frame V)) (x y v : V) :
    coordinate fs x y v + coordinate fs y x v = prices fs (across x y) := by
  have e : (fun D => separates x y x v D + separates y x y v D) = across x y := by
    funext D
    by_cases i : D x <;> by_cases j : D y <;> by_cases k : D v <;>
      simp [separates,across,indicator,i,j,k,Rat.add_zero,Rat.zero_add]
  rw [coordinate,coordinate,sepDist,sepDist,← prices_add,e]

end

end Orienteering.Growth.Cuts
