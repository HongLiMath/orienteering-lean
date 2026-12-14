import Orienteering.CutCatalog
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

variable {ds levels : List (Atom V)} {aa bb : Atom V} {rows : V → List (Atom V)}

variable {F : Rat → Rat} {offset : Rat}

variable {l r limit : Rat} {js : List Job} {rs : List Rat} {flags : List (V → Bool)}


theorem zero_sample (here : job I A ∈ js) (fixed : A x = true) (pos : 0 ≤ lam)
    (cap : lam ≤ top limit js) (nn : 0 ≤ η) (m : Nat) (y : V) :
    approximation I A lam η m
      (restrictTo x y (skipped (catalog I A js limit η m))) = 0 := by
  refine Eq.trans (congr_total _ ?_) (sum_zero _)
  intro k mk
  have ken : k ≤ m := Nat.le_of_lt (List.mem_range.mp mk)
  have eq : rate (sample I A lam ((k:Rat)*η))
      (restrictTo x y (skipped (catalog I A js limit η m))) = 0 := by
    refine Eq.trans (congr_total _ ?_) (sum_zero _)
    intro v _
    have m := catalog_has here fixed pos cap nn ken v
    rw [restrictTo,skipped,if_pos m]
    split <;> rw [Rat.zero_mul]
  rw [eq,Rat.zero_mul]

theorem missed_price (here : job I A ∈ js) (fixed : A x = true) (pos : 0 ≤ lam)
    (cap : lam ≤ top limit js) (nn : 0 ≤ η) (cover : ∀ z, I.d x z ≤ (m:Rat)*η)
    (y : V) :
    prices (run I A lam).periods (restrictTo x y (skipped (catalog I A js limit η m))) ≤
      Param.error I.vertices.length η := by
  have u := (sampled_prices fixed (skipped_weights (catalog I A js limit η m) x y) pos nn cover).1
  rw [zero_sample here fixed pos cap nn m y,Rat.zero_add] at u
  exact u

theorem Layers.skips (lay : Layers fs (run I A lam).periods (run I A lam).last x y ρ ds)
    (here : job I A ∈ js) (fixed : A x = true) (pos : 0 ≤ lam)
    (cap : lam ≤ top limit js) (nn : 0 ≤ η) (cover : ∀ z, I.d x z ≤ (m:Rat)*η) :
    mass ds (skipped (catalog I A js limit η m)) ≤ Param.error I.vertices.length η :=
  Rat.le_trans (lay.bound _ (skipped_nn _)) (missed_price here fixed pos cap nn cover y)

end

end Orienteering.Growth.Cuts
