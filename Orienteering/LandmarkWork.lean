import Orienteering.LandmarkRun

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}

variable {xs ys zs : List V}


def sizeOfResult (out : Result V) :=
  out.1.length + out.2.length + (arcs out.1).length + (arcs out.2).length

def work (n p : Nat) (row : List V × Result V × Nat) :=
  sizeOfResult row.2.1 + row.2.2 * (1 + iterations [((),())] n p)

def rowBound (N n p j : Nat) :=
  (2*j + 4 + 4*(j * lengthBound N n p)) + (3*j)*(1+iterations [((),())] n p)

def budget (k n p N : Nat) :=
  Refine.listBound N (2*k+1) * rowBound N n p (2*k+2)

include ok in
theorem single_work (mem : (ys,(ts,us),m) ∈ solve I r u v k) :
    work r.count r.precision (ys,(ts,us),m) ≤
      rowBound I.vertices.length r.count r.precision (2*k+2) := by
  obtain ⟨zs,a,eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl,eq'⟩ := Prod.mk.inj eq
  rw [execute_spec] at eq'
  obtain ⟨e,rfl⟩ := Prod.mk.inj eq'
  obtain ⟨m,g⟩ := List.mem_filter.mp a
  have len : zs.length + 1 ≤ 2*k+2 := Nat.succ_le_succ (word_length m)
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at g
  have b := build_spec ok (List.Sublist.refl zs) g.1 g.2
  rw [e] at b
  have s₁ := b.first.size
  have s₂ := b.second.size
  have c := b.first.count
  have one := b.one
  simp only [capSize,req_count,mark] at s₁ s₂ c one
  have le := Nat.mul_le_mul_right (lengthBound I.vertices.length r.count r.precision) len
  apply Nat.add_le_add _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 len))
  dsimp only [sizeOfResult]
  omega

include ok in
theorem total_work (u v : V) (k : Nat) :
    Growth.Param.visits (work r.count r.precision) (solve I r u v k) ≤
      budget k r.count r.precision I.vertices.length := by
  unfold budget
  have len : (solve I r u v k).length ≤ Refine.listBound I.vertices.length (2*k+1) := by
    rw [solve,List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) (Refine.words_size I.vertices _)
  refine Nat.le_trans (visits_bound ?_) (Nat.mul_le_mul_right _ len)
  rintro ⟨ys,⟨ts,us⟩,j⟩ m
  exact single_work ok m

end Orienteering.Discount.Landmark
