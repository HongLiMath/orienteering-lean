import Orienteering.CutSpan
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

variable {xs : List V} {ins outs : Pairs V}

variable {ys vs ls rs₀ : List V} {f : V → Bool} {a : V} {R γ : Rat}

variable {i j : V} {lo hi : List V}


/-- Use the price cut only where the projection does not determine
ownership. The midpoint comparisons have been multiplied by two. -/
def front (I : Instance V) (a : V) (γ : Rat) (f : V → Bool) (i j : V) :=
  let c := I.d a i + I.d a j
  I.vertices.filter fun z =>
    decide (2*I.d a z < c - 8*γ ∨ (2*I.d a z ≤ c + 8*γ ∧ f z = f i))

def InOrder (I : Instance V) (a : V) (γ : Rat) (lo hi : List V) (x y : V) :=
  (∀ z ∈ lo, I.d a z ≤ I.d a x + 6*γ) ∧ (∀ z, I.d a z < I.d a y - 6*γ → z ∈ hi)

omit [DecidableEq V] in
theorem front_mem (I : Instance V) (a : V) (γ : Rat) (f : V → Bool) (i j v : V) :
    v ∈ front I a γ f i j ↔ 2*I.d a v < I.d a i + I.d a j - 8*γ ∨
      (2*I.d a v ≤ I.d a i + I.d a j + 8*γ ∧ f v = f i) := by
  simp only [front,List.mem_filter,I.complete,true_and,decide_eq_true_eq]

omit [DecidableEq V] in
theorem nested_front (p : 0 ≤ γ) (bounds : InOrder I a γ lo hi x y)
    (lc : 2*I.d a x + 20*γ < I.d a i + I.d a j)
    (rc : I.d a i + I.d a j < 2*I.d a y - 20*γ)
    (back : I.d a i - I.d a j ≤ γ) (f : V → Bool) :
    let mid := front I a γ f i j
    lo ⊆ mid ∧ mid ⊆ hi ∧ InOrder I a γ lo mid x i ∧ InOrder I a γ mid hi j y := by
  refine ⟨?_,?_,⟨bounds.1,?_⟩,⟨?_,bounds.2⟩⟩
  · intro z hz
    have := bounds.1 z hz
    exact (front_mem ..).mpr (.inl (by grind))
  · intro z hz
    have := (front_mem ..).mp hz
    exact bounds.2 z (by grind)
  · intro z hz
    exact (front_mem ..).mpr (.inl (by grind))
  intro z hz
  have := (front_mem ..).mp hz
  grind

omit [DecidableEq V] in
theorem forced_sides (pos : 0 ≤ γ) (lim : Strip.Limited I a γ ((ls++[i])++j::ys))
    (f : V → Bool)
    (left : ∀ z ∈ ls++[i], f z = true ↔ f x = true)
    (right : ∀ z ∈ j::ys, ¬(f z = true ↔ f x = true)) :
    (∀ z ∈ ls++[i], z ∈ front I a γ f i j) ∧
    (∀ z ∈ j::ys, z ∉ front I a γ f i j) := by
  have mi : i ∈ ls++[i] := List.mem_append.mpr (.inr (.head _))
  have ei := left i mi
  have back := Strip.backtrack pos lim (u := i) (v := j)
    ((Strip.pairs_join _ _ _).mpr (.inr (.inr ⟨mi,.head _⟩)))
  constructor
  · intro z m
    have := Strip.left_bound pos (Strip.limit_left lim) m
    have := left z m
    rw [front_mem]; grind
  intro z m
  have := Strip.right_bound pos (Strip.limit_right lim) m
  have := right z m
  rw [front_mem]; grind

end

end Orienteering.Growth.Cuts
