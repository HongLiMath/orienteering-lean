import Orienteering.CutCoordinate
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

open Trim


theorem clock_contraction (T K a b c d : Rat)
    (lc : c ≤ K) (ld : d ≤ K)
    (ea : a = T ∨ b = T)
    (ac : a ≤ c) (bd : b ≤ d) :
    gap (collapse T (2*K) (c+K-d)) T ≤ gap (a+T-b) T := by
  have left : T - gap (a+T-b) T ≤ a := by unfold gap; split <;> grind
  have right : T - gap (a+T-b) T ≤ b := by unfold gap; split <;> grind
  have nn := gap_nonneg (a+T-b) T
  rw [collapse]
  split
  · rw [gap,if_pos (by assumption)]; grind
  split
  · rw [gap,if_pos Rat.le_refl]; grind
  rw [gap]; split <;> grind

theorem refined_at (I : Instance V) (p : V → Bool) (a : A x = true) (b : A y = true)
    (pos : 0 ≤ lam) (v : V) (ρ : Rat) :
    let fs := (run I A lam).periods
    let gs := (run (muted I p) A lam).periods
    Refined (meetTime fs x y) (prices gs (across x y)) ρ
      (coordinate fs x y v) (coordinate gs x y v) := by
  dsimp only
  have old := (record I A pos).1
  have new := (record (muted I p) A pos).1
  have s := first_bound new y x v
  have m := first_either old x y v
  rw [meet_symm old b a] at m
  rw [meet_symm new b a] at s
  left
  rw [meet_total new a b,first_formula old a b,first_formula new a b]
  exact clock_contraction _ _ _ _ _ _ (first_bound new _ _ _) s m
    (first_later I p a pos y v) (first_later I p b pos x v)

theorem later (I : Instance V) (p : V → Bool) (a : A x = true) (b : A y = true)
    (pos : 0 ≤ lam) :
    prices (run I A lam).periods (across x y) ≤ prices (run (muted I p) A lam).periods (across x y) := by
  rw [meet_total (record I A pos).1 a b,meet_total (record (muted I p) A pos).1 a b]
  exact Rat.mul_le_mul_of_nonneg_left (first_later I p a pos y y) (by decide)

theorem center_if_omitted (h : History I A lam fs s) (a : A x = true) (b : A y = true)
    (block : Block fs s D) (dx : D x) (dy : D y) (out : ¬ D v) :
    coordinate fs x y v = meetTime fs x y := by
  have f : firstTime fs x y v = meetTime fs x y := by
    apply full_time h
    intro E e ex ey ev
    rcases h.nested block e with le | le | dis
    · exact ey (le dy)
    · exact out (le ev)
    exact dis dx ex
  have g : firstTime fs y x v = meetTime fs y x := by
    apply full_time h
    intro E e ey ex ev
    rcases h.nested block e with le | le | dis
    · exact ex (le dx)
    · exact out (le ev)
    exact dis dy ey
  rw [first_formula h a b,f,g,meet_symm h b a]
  grind

end

end Orienteering.Growth.Cuts
