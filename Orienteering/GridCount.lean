import Orienteering.GridQuota

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}

variable {l r limit : Rat} {js : List Job} {H : Region V → Prop}
  {bs ps : List (V → Bool)} {p : V → Bool} {D B : Region V}

variable {y : V} {us ws : V → List (Atom V)}


def countBound (n : Nat) := gridCount n * (1 + pairSize n)

theorem pair_size_le {k n : Nat} (a : k ≤ n) : pairSize k ≤ pairSize n :=
  Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 3 a) a)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_succ (Nat.mul_le_mul_left 3 a)) a) a)

open Poly

theorem count_poly : Poly countBound := by
  have e : Poly (fun n => 3*n) := (constant 3).times input
  exact grid_poly.times ((constant 1).plus
    ((e.times input).plus (((e.plus (constant 1)).times input).times input)))

theorem paths_poly : ∃ c d : Nat, ∀ {js : List Job} {m n : Nat}, Size js m n →
    ∀ {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {x y : V} {η limit : Rat},
      job I A ∈ js → A x = true → A y = true → 0 ≤ η → limit ≤ (m : Rat)*η →
      (∀ z, I.d x z ≤ limit) →
      (paths I A x y js limit η m).length + gridScans js limit η m ≤ c*(n+1)^d := by
  obtain ⟨c,d,h⟩ := count_poly.plus scans_poly
  refine ⟨c,d,?_⟩
  intro js m n size V inst I A x y η limit here start finish mesh cover diam
  rw [paths,List.length_map]
  have le : I.vertices.length ≤ n := size.order _ here
  refine Nat.le_trans (Nat.add_le_add ?_ (grid_scans size _ _)) (h n)
  exact Nat.le_trans (all_size here start finish mesh cover diam x 0 1).1
    (Nat.mul_le_mul (grid_count size _ _) (Nat.add_le_add_left (pair_size_le le) _))

end Orienteering.Growth.Param
