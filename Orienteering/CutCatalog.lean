import Orienteering.CutCover
import Orienteering.ParamPrices

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

open Param Classical
variable {g : Region V → Rat} {η : Rat}

open Prune.Path
section
variable {Q : Region V} {D : Region V} {μ : V → V → Rat} {o : Offer V}

variable {v : V} {ρ : Rat}

open Trim

variable {ds levels : List (Atom V)} {aa bb : Atom V} {rows : V → List (Atom V)}

variable {F : Rat → Rat} {offset : Rat}

variable {l r limit : Rat} {js : List Job} {rs : List Rat} {flags : List (V → Bool)}


def mask (s : State V) (x : V) := fun v => decide (s.rep v = s.rep x)

def catalog (I : Instance V) (A : V → Bool) (js : List Job) (limit η : Rat) (m : Nat) :=
  (samples (grid js limit η m)).flatMap fun u =>
    (moments η m).flatMap fun t =>
      let z := sample I A u t
      I.vertices.map (mask z)

def Listed (flags : List (V → Bool)) (D : Region V) :=
  ∃ f ∈ flags, ∀ v, f v = true ↔ D v

noncomputable def skipped (flags : List (V → Bool)) (D : Region V) : Rat :=
  if Listed flags D then 0 else 1

theorem catalog_has (here : job I A ∈ js) (fixed : A x = true) (pos : 0 ≤ lam)
    (cap : lam ≤ top limit js) (nn : 0 ≤ η) (mk : n ≤ m) (v : V) :
    Listed (catalog I A js limit η m) ((sample I A lam ((n:Rat)*η)).cell v) := by
  obtain ⟨u,mu,ag⟩ := representative here fixed pos cap nn m
  refine ⟨mask (sample I A u ((n:Rat)*η)) v,List.mem_flatMap.mpr ⟨u,mu,List.mem_flatMap.mpr
    ⟨(n:Rat)*η,List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),rfl⟩,
      List.mem_map.mpr ⟨v,I.complete v,rfl⟩⟩⟩,?_⟩
  intro w
  rw [(ag n mk).cell]
  exact decide_eq_true_iff

theorem catalog_size (I : Instance V) (A : V → Bool) (js : List Job) (limit η : Rat) (m : Nat) :
    (catalog I A js limit η m).length ≤ 2*(grid js limit η m).length*((m+1)*I.vertices.length) := by
  refine Nat.le_trans (flat_bound (k := (m+1)*I.vertices.length) ?_)
    (Nat.mul_le_mul_right _ (samples_le _))
  intro u _
  refine Nat.le_trans (flat_bound (k := I.vertices.length) ?_) (by simp [moments])
  intro t _
  simp

omit [DecidableEq V] in
theorem skipped_nn (flags : List (V → Bool)) (D : Region V) : 0 ≤ skipped flags D := by
  unfold skipped; split <;> grind

omit [DecidableEq V] in
theorem skipped_weights (flags : List (V → Bool)) (x y : V) :
    Weights (restrictTo x y (skipped flags)) := by
  constructor
  · simp [restrictTo,Prune.full]
  intro D
  unfold restrictTo skipped
  split <;> (try split) <;> grind

end

end Orienteering.Growth.Cuts
