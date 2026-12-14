import Orienteering.Adaptive

/-! Count generated rows and comparisons, charging the full product for
each short-circuit search in the test. This includes a second pass to
materialize the accepted routes after screening. -/
namespace Orienteering.Knapsack
variable {V : Type} (I : Instance V) [DecidableEq V] (c : V → Nat) (forced : V → Bool)

def scans : List V → Nat
  | [] => 0
  | v::vs =>
    let qs := choices forced v (table I c forced vs)
    scans vs + (qs.length + Frontier.tests (cost c) (value I) qs)

def passBound (N K : Nat) :=
  let b := N*K + 1
  (b+b) + (b+b)*(b+b)

theorem scan_bound {N K : Nat} (cap : ∀ z, c z ≤ K) {vs : List V} (len : vs.length ≤ N) :
    scans I c forced vs ≤ vs.length * passBound N K := by
  induction vs with
  | nil => simp [scans]
  | cons v vs ih =>
    have l : vs.length ≤ N := Nat.le_trans (Nat.le_succ _) len
    have b := Nat.le_trans (table_count I c forced cap vs)
      (Nat.succ_le_succ (Nat.mul_le_mul_right K l))
    have length : (choices forced v (table I c forced vs)).length ≤ (N*K+1)+(N*K+1) := by
      rw [choices,List.length_append,List.length_map]
      apply Nat.add_le_add b
      split
      · exact Nat.zero_le _
      exact b
    rw [scans,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add (ih l) (Nat.add_le_add length
      (Nat.le_trans (Frontier.tests_le _ _ _) (Nat.mul_le_mul length length)))

end Orienteering.Knapsack

namespace Orienteering.Incident
open Strip
variable {V : Type} (I : Instance V) [DecidableEq V]

def screenScans (x y : V) (R : Rat) (A : List V) :=
  let s := Knapsack.scans I (ticket I x y R) (mandatory x y) A
  let k := (rows I x y R A).length
  2*s + (k + k*(1+(orderedPairs I).length)*(k+1))

def screenBound (N : Nat) :=
  let k := budgetCount N
  2*(N*Knapsack.passBound N (2*cap (N+1))) + (k + k*(1+N*N)*(k+1))

theorem screen_bound (x y : V) (R : Rat) {A : List V} (len : A.length ≤ I.vertices.length) :
    screenScans I x y R A ≤ screenBound I.vertices.length := by
  have t := size_bound I x y R len
  have s := Nat.le_trans (Knapsack.scan_bound I _ (mandatory x y) (ticket_le I x y R) len)
    (Nat.mul_le_mul_right _ len)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ s)
    (Nat.add_le_add t (Nat.mul_le_mul
      (Nat.mul_le_mul t (Nat.add_le_add_left (pair_size I) _)) (Nat.succ_le_succ t)))

end Orienteering.Incident
