import Orienteering.ParamWork

namespace Orienteering.Growth.Param

variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {s q : State V} {x y : V} {w v : Range} {t u z : Rat}

universe u'

def visits {α : Type u'} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: xs => f a + visits f xs

theorem visits_bound {α : Type u'} {f : α → Nat} {n : Nat} {xs : List α}
    (each : ∀ x ∈ xs, f x ≤ n) : visits f xs ≤ xs.length * n := by
  induction xs with
  | nil => simp [visits]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp each
    specialize ih b
    rw [visits,List.length_cons,Nat.succ_mul]
    omega

def workAt (I : Instance V) (A : V → Bool) (high η : Rat) (m : Nat) :=
  visits (fun t => visits (fun e => switchWork I A t e high) (checks I)) (moments η m)

def Job.work (j : Job) (high η : Rat) (m : Nat) :=
  @workAt j.U j.eq j.data j.keep high η m

def gridScans (js : List Job) (limit η : Rat) (m : Nat) :=
  visits (fun j => j.work (top limit js) η m) js

def gridScanBound (n : Nat) := n*((n+1)*(testCount n * switchBound n))

variable {js : List Job} {m n : Nat}

theorem workAt_bound (size : I.vertices.length ≤ n) (ticks : m ≤ n) (A : V → Bool)
    (high η : Rat) :
    workAt I A high η m ≤ (n+1)*(testCount n * switchBound n) := by
  refine Nat.le_trans (visits_bound ?_) (Nat.mul_le_mul_right _ ?_)
  · intro t _
    exact Nat.le_trans (visits_bound (n := switchBound n) (fun _ _ => switch_bound size _ _ _ _))
      (Nat.mul_le_mul_right _ (test_count size))
  simp [moments,ticks]

theorem grid_scans (size : Size js m n) (limit η : Rat) :
    gridScans js limit η m ≤ gridScanBound n := by
  refine Nat.le_trans (visits_bound ?_) (Nat.mul_le_mul_right _ size.jobs)
  intro j mem
  exact @workAt_bound j.U j.eq j.data m n (size.order j mem) size.ticks j.keep _ _

open Poly

theorem scans_poly : Poly gridScanBound := input.times (succ.times (test_poly.times switch_poly))

/-- A uniform count of generated multipliers and search inspections.
Sorting the resulting rational list is a separate operation. -/
theorem uniform_bound :
    ∃ C d : Nat, ∀ {js : List Job} {m n : Nat}, Size js m n → ∀ limit η,
      (grid js limit η m).length + gridScans js limit η m ≤ C * (n+1)^d := by
  obtain ⟨C,d,h⟩ := grid_poly.plus scans_poly
  exact ⟨C,d,fun size limit η => Nat.le_trans
    (Nat.add_le_add (grid_count size limit η) (grid_scans size limit η)) (h _)⟩

end Orienteering.Growth.Param
