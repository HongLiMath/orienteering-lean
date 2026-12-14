import Orienteering.RecoveryEuler
import Orienteering.BandInstall

namespace Orienteering.Discount.Recovery
open DP Growth Poly Growth.Meter Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z : V}
  {n m k j : Nat} {xs : List V} {H es : Pairs V} {c : V × V → Rat}

open Carve.Band.Boundary
variable {allowed : V × V → Bool}

/-- Each real edge is expanded using the exact Bellman tie rule. -/
def expand (I : Instance V) (allowed : V × V → Bool) (j : Nat) (k : Nat) :
    Pairs V → Result (Pairs V)
  | [] => ⟨[],1⟩
  | e::es =>
    let a := solve I (Gap.toll I allowed e) j e.2 k e.1
    let b := expand I allowed j k es
    ⟨a.out ++ b.out,a.work+4*a.out.length+6+b.work⟩

theorem expand_eq (I : Instance V) (allowed : V × V → Bool) (j k : Nat) (es : Pairs V) :
    (expand I allowed j k es).out = Gap.expand I allowed k es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [expand]
    simp only [solve,solve_eq,ih,Gap.expand,List.flatMap_cons,Gap.routeEdge]

def expandCost (n j : Nat) := solveCost n j + 4*(n+1)+6

theorem expand_le (hi : I.vertices.length ≤ n) (hk : k ≤ n) (j : Nat)
    (allowed : V × V → Bool) (es : Pairs V) :
    (expand I allowed j k es).work ≤ es.length*expandCost n j+1 := by
  induction es with
  | nil => simp [expand]
  | cons e es ih =>
    have a := solve_le (Gap.toll I allowed e) j e.1 e.2 hi hk
    have b : (solve I (Gap.toll I allowed e) j e.2 k e.1).out.length ≤ n+1 := by
      simp only [solve,solve_eq]
      exact Nat.le_trans (solve_spec ..).2 (Nat.succ_le_succ hk)
    rw [expand,List.length_cons,Nat.succ_mul es.length (expandCost n j)]
    have bound := Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add a
      (Nat.mul_le_mul_left 4 b)) 6) ih
    refine Nat.le_trans bound (Nat.le_of_eq ?_)
    rw [← Nat.add_assoc]
    exact congrArg (fun a => a+1) (Nat.add_comm _ _)

/-- With an empty list of gaps there is a single recovery branch.
Avoid evaluating the alternative branch, even on malformed guesses. -/
def path (I : Instance V) (x y : V) (H es : Pairs V) : Result (List V) :=
  let more := expand I (fun _ => true) 8 I.vertices.length es
  let a := tour x y (H ++ es ++ more.out)
  ⟨a.out,more.work+a.work+8*H.length+4*es.length+I.vertices.length+8⟩

theorem path_eq (I : Instance V) (x y : V) (H es : Pairs V) (xs : List V) :
    (path I x y H es).out = (plan I (I.d x) x y [] 0 [] H).choose I xs es := by
  rw [path]
  simp only [tour_eq,expand_eq]
  unfold Growth.Completion.Plan.choose
  rw [if_neg (by intro h; exact Nat.lt_irrefl 0 h.1)]
  rfl

def pathSize (n : Nat) := n+n*(n+2)

def pathCost (n : Nat) := n*expandCost n 8+1+tourCost (pathSize n)+8*n+4*n+n+8

theorem path_le (hi : I.vertices.length ≤ n) (hh : H.length ≤ n) (he : es.length ≤ n)
    (x y : V) : (path I x y H es).work ≤ pathCost n := by
  let more := expand I (fun _ => true) 8 I.vertices.length es
  have em : more.work ≤ n*expandCost n 8+1 := Nat.le_trans (expand_le hi hi _ _ _)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ he) _)
  have sz : (H ++ es ++ more.out).length ≤ pathSize n := by
    unfold more
    rw [expand_eq]
    have le := Gap.size_bound I (fun _ => true) I.vertices.length H es []
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at le
    exact Nat.le_trans le (Nat.add_le_add hh (Nat.mul_le_mul he (Nat.add_le_add_right hi 2)))
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add em (tour_le x y sz)) (Nat.mul_le_mul_left 8 hh))
    (Nat.mul_le_mul_left 4 he)) hi) _

theorem path_poly {f : Nat → Nat} (h : Poly f) : Poly (fun n => pathCost (f n)) := by
  have ex := ((solve_poly h (constant 8)).plus
    ((constant 4).times (h.plus (constant 1)))).plus (constant 6)
  have len := h.plus (h.times (h.plus (constant 2)))
  exact ((((((h.times ex).plus (constant 1)).plus (tour_poly len)).plus
    ((constant 8).times h)).plus ((constant 4).times h)).plus h).plus (constant 8)

end Orienteering.Discount.Recovery
