import Orienteering.CutPersistence
import Orienteering.ParamPrices

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

open Param Classical
variable {g : Region V → Rat} {η : Rat}


omit [DecidableEq V] in
theorem sum_le {U : Type} {f k : U → Rat} (xs : List U)
    (le : ∀ v ∈ xs, f v ≤ k v) : total f xs ≤ total k xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons v vs ih =>
    have h := le v (.head _)
    specialize ih (fun w m => le w (.tail _ m))
    simp only [total]
    grind

def Away (p : V → Bool) (g : Region V → Rat) :=
  ∀ D, g D ≠ 0 → ∀ v, D v → p v = true

theorem compare_rates (a : Sound I A s) (b : Sound I A q) (wgt : Weights g)
    (h : ∀ u, g (s.cell u) ≠ 0 → s.cell u = q.cell u ∧ (s.active u ↔ q.active u)) :
    rate s g ≤ rate q g := by
  let f := fun u v => if v = q.rep u then g (s.cell u) * s.increase 1 u else 0
  have left : rate s g = total (fun u => total (f u) q.roots) s.roots := by
    refine congr_total _ ?_
    intro r _
    have one := single_sum b.nodup (q.rep r) (fun _ => g (s.cell r) * s.increase 1 r)
    rw [if_pos (b.listed r)] at one
    exact one.symm
  rw [left,swap]
  refine sum_le _ ?_
  intro v mv
  have one := single_sum a.nodup (s.rep v) (fun _ => g (q.cell v) * q.increase 1 v)
  rw [if_pos (a.listed v)] at one
  rw [← one]
  apply sum_le
  intro u mu
  have nn : 0 ≤ g (q.cell v) * q.increase 1 v := by
    have := (wgt.bounded (q.cell v)).1
    unfold State.increase
    split <;> grind
  unfold f
  by_cases eq : v = q.rep u
  · rw [if_pos eq]
    by_cases zero : g (s.cell u) = 0
    · rw [zero,Rat.zero_mul]
      split <;> grind
    obtain ⟨cells,active⟩ := h u zero
    have same : q.rep v = q.rep u := (b.root _ mv).trans eq
    have link : s.cell u v := cells.symm ▸ (show q.cell u v from same)
    have root : u = s.rep v := (a.root _ mu).symm.trans (Eq.symm link)
    have other : q.cell u = q.cell v := by unfold State.cell; rw [same]
    have live : s.active u ↔ q.active v := by rw [active]; unfold State.active; rw [same]
    simp only [if_pos root,cells,other,State.increase,live]
    exact Rat.le_refl
  rw [if_neg eq]
  split <;> grind

end Orienteering.Growth.Cuts
