import Orienteering.ManyRings
import Orienteering.Asymptotics
import Orienteering.Bounds

namespace Orienteering.Discount

open DP Growth
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {es qs ds : List (V × V)} {n m : Nat} {cost : V × V → Rat}

open Growth.Param
variable {A : V → Bool} {s : Growth.State V} {fs : List (Frame V)} {lam : Rat}
  {b c : Block V} {bs : List (Block V)} {e : V × V} {R : Rat}

namespace Reserve
variable {g t : Rat} {pack : List (Block V)} {u v : V} {base : V → Bool} {q : Trip V}

variable {k δ rad : Rat} {points : List V} {paths : List (Slice V)} {h : Slice V}
  {rings : List (Ring V)} {z : Ring V}


open Poly

def choices (N : Nat) := N*((3*N*N)*(3*N*N))

theorem choices_poly : Poly choices := by
  have a := ((constant 3).times input).times input
  exact input.times (a.times a)

theorem fixed_power (n : Nat) : Poly (fun N => (choices N)^n) := by
  induction n with
  | zero => exact constant 1
  | succ n ih =>
    have k := ih.times choices_poly
    simp only [Nat.pow_succ]
    exact k

omit [DecidableEq V] in
theorem links_count (xs : List V) (cs : List (Slice V)) :
    (linksFor xs cs).length ≤ xs.length * (cs.length * cs.length) := by
  unfold linksFor
  apply flat_bound
  intro v _
  apply flat_bound
  intro u _
  rw [List.length_map]
  exact Nat.le_refl _

theorem catalog_length (I : Instance V) (A : V → Bool) (pos : 0 ≤ lam)
    (g : Rat) (base : V → Bool) :
    (catalog I A lam g base).length ≤ 3*I.vertices.length*I.vertices.length := by
  have h := (increments_bound (record I A pos).1).1
  exact Nat.le_trans (List.length_filterMap_le ..)
    (Nat.le_trans h (Nat.mul_le_mul_right _ (length_bound I A pos)))

omit [DecidableEq V] in
theorem systems_bound {U : Type} (xs : List U) (n : Nat) :
    (systems xs n).length ≤ xs.length ^ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [systems,Nat.pow_succ,Nat.mul_comm]
    apply flat_bound
    intro a _
    rw [List.length_map]
    exact ih

theorem menu_size (I : Instance V) (A : V → Bool) (pos : 0 ≤ lam)
    (g : Rat) (base : V → Bool) (n : Nat) :
    (menu I A lam g base n).length ≤ (choices I.vertices.length)^n := by
  have h := catalog_length I A pos g base
  have le := Nat.le_trans (links_count I.vertices (catalog I A lam g base))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul h h))
  exact Nat.le_trans (systems_bound _ _) (Nat.pow_le_pow_left le n)


end Reserve

end Orienteering.Discount
