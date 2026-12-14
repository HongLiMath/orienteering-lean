import Orienteering.ParamGrid
import Orienteering.FixedCosts

namespace Orienteering.Growth.Param

variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {s q : State V} {x y : V} {w v : Range} {t u z : Rat}

/-- n bounds the number of vertices of any job, the job count and the
number of mesh steps. No bound on rewards or on the search endpoint is used. -/
def termCount (n : Nat) := n + n*(n*2) + 2
def testCount (n : Nat) := n + n*n
def pointCount (n : Nat) := n*(n+1) + n + (n+1)*testCount n
def gridCount (n : Nat) := n*pointCount n + 2

variable {n m : Nat} {js : List Job} {high limit η : Rat}

omit [DecidableEq V] in
theorem term_count (size : I.vertices.length ≤ n) :
    (allTerms I).length ≤ termCount n := by
  have pair : (I.vertices.flatMap (fun x =>
      I.vertices.flatMap fun y => [Term.gap x y,Term.halfGap x y])).length ≤ n*(n*2) := by
    refine Nat.le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ size)
    intro v _
    exact Nat.le_trans (flat_bound (k := 2) (fun _ _ => Nat.le_refl _)) (Nat.mul_le_mul_right _ size)
  simp only [allTerms,List.length_cons,List.length_append,List.length_map,termCount]
  omega

omit [DecidableEq V] in
theorem comparisons (size : I.vertices.length ≤ n) (w : Range) (p q : Cursor V) :
    (intercepts I w p q).length ≤ termCount n * termCount n := by
  have terms := term_count size
  exact Nat.le_trans (flat_bound (fun _ _ => by rw [List.length_map]; exact terms))
    (Nat.mul_le_mul_right _ terms)

omit [DecidableEq V] in
theorem test_count (size : I.vertices.length ≤ n) : (checks I).length ≤ testCount n := by
  rw [checks,List.length_append,List.length_map]
  exact Nat.add_le_add size (Nat.le_trans (flat_bound (fun _ _ => by rw [List.length_map]; exact size))
    (Nat.mul_le_mul_right _ size))

theorem point_count (size : I.vertices.length ≤ n) (mesh : m ≤ n) (A : V → Bool)
    (high limit η : Rat) : (localPoints I A high limit η m).length ≤ pointCount n := by
  rw [localPoints,List.length_append,List.length_append,List.length_map]
  refine Nat.add_le_add (Nat.add_le_add (Nat.le_trans (breaks_count ..)
    (Nat.mul_le_mul size (Nat.succ_le_succ mesh))) size) ?_
  refine Nat.le_trans (flat_bound (k := testCount n) ?_) (Nat.mul_le_mul_right _ ?_)
  · intro t _
    rw [List.length_map]
    exact test_count size
  simp [moments,mesh]

theorem flat_jobs {α : Type 1} {β : Type} {xs : List α} {f : α → List β} {k : Nat}
    (h : ∀ j ∈ xs, (f j).length ≤ k) : (xs.flatMap f).length ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    specialize ih b
    omega

structure Size (js : List Job) (m n : Nat) : Prop where
  jobs : js.length ≤ n
  ticks : m ≤ n
  order : ∀ j ∈ js, j.data.vertices.length ≤ n

theorem grid_count (size : Size js m n) (limit η : Rat) :
    (grid js limit η m).length ≤ gridCount n := by
  have bound : (allPoints js limit η m).length ≤ n*pointCount n := by
    refine Nat.le_trans (flat_jobs (k := pointCount n) ?_) (Nat.mul_le_mul_right _ size.jobs)
    intro j mem
    exact @point_count j.U j.eq j.data n m (size.order j mem) size.ticks j.keep _ _ _
  have le := List.length_filter_le
    (fun x => decide (0 ≤ x ∧ x ≤ top limit js)) (allPoints js limit η m)
  simp only [grid,ordered,core,gridCount,List.length_cons,List.length_append,List.length_nil,
    List.length_mergeSort]
  omega

open Poly

theorem term_poly : Poly termCount :=
  (input.plus (input.times (input.times (constant 2)))).plus (constant 2)

theorem test_poly : Poly testCount := input.plus square

theorem grid_poly : Poly gridCount :=
  (input.times (((input.times succ).plus input).plus (succ.times test_poly))).plus (constant 2)

end Orienteering.Growth.Param
