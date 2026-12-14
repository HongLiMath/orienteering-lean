import Orienteering.CutSingle
import Orienteering.ParamPrices
import Orienteering.Midpoints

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

variable {xs : List V} {ins outs : Pairs V}

variable {ys vs ls rs₀ : List V} {f : V → Bool} {a : V} {R γ : Rat}

variable {i j : V} {lo hi : List V}


omit [DecidableEq V] in
theorem start_span (pos : 0 ≤ γ) (lim : Strip.Limited I a γ vs)
    (start : Strip.starts x vs) (m : v ∈ vs) :
    I.d a x ≤ I.d a v + γ ∧ (I.d x v ≤ γ ∨ I.d x v ≤ 2*(I.d a v-I.d a x)) := by
  obtain ⟨zs,rfl⟩ := start
  refine ⟨Strip.right_bound pos lim m,?_⟩
  rcases List.mem_cons.mp m with rfl | h
  · exact .inl (by rw [I.diag]; exact pos)
  have edge : (x,v) ∈ Grid.pairs (x::zs) :=
    List.mem_append.mpr (.inl (List.mem_map.mpr ⟨v,h,rfl⟩))
  exact (Grid.projection I (a := a) (x := x) (y := v) pos (lim _ edge)).2

omit [DecidableEq V] in
theorem end_span (pos : 0 ≤ γ) (lim : Strip.Limited I a γ vs)
    (endAt : Strip.ends y vs) (m : v ∈ vs) :
    I.d a v ≤ I.d a y + γ ∧ (I.d y v ≤ γ ∨ I.d y v ≤ 2*(I.d a y-I.d a v)) := by
  obtain ⟨zs,rfl⟩ := endAt
  refine ⟨Strip.left_bound pos lim m,?_⟩
  rcases List.mem_append.mp m with h | e
  · have edge := (Strip.pairs_join zs [y] (v,y)).mpr (.inr (.inr ⟨h,.head _⟩))
    rw [I.symm y v]
    exact (Grid.projection I (a := a) (x := v) (y := y) pos (lim _ edge)).2
  obtain rfl := List.mem_singleton.mp e
  exact .inl (by rw [I.diag]; exact pos)

omit [DecidableEq V] in
theorem center_spaced (pos : 0 ≤ γ) (lim : Strip.Limited I a γ vs)
    (ed : Strip.Ends x y vs) (m : i ∈ vs) (n : j ∈ vs)
    (away : ClearEnds I x y (50*γ) D) (opposite : ¬(D i ↔ D j)) :
    2*I.d a x + 20*γ < I.d a i + I.d a j ∧
      I.d a i + I.d a j < 2*I.d a y - 20*γ := by
  constructor
  · apply Rat.not_le.mp
    intro bad
    have := start_span pos lim ed.1 m
    have := start_span pos lim ed.1 n
    exact opposite ((away.1 i (by grind)).symm.trans (away.1 j (by grind)))
  apply Rat.not_le.mp
  intro bad
  have := end_span pos lim ed.2 m
  have := end_span pos lim ed.2 n
  exact opposite ((away.2 i (by grind)).symm.trans (away.2 j (by grind)))

end

end Orienteering.Growth.Cuts
