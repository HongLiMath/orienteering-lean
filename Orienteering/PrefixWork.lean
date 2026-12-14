import Orienteering.PrefixLower

/-! Count the key comparisons made by the list implementation, including
the last compression by cost. The inspection counts for the entire
table also charge each candidate passed through either filter. -/
namespace Orienteering.Frontier
variable {A K : Type} [DecidableEq K] (key : A → K) (score : A → Rat)

def probes (p : A) : List A → Nat
  | [] => 0
  | q::qs => 1 + if key p = key q then 0 else probes p qs

def tests : List A → Nat
  | [] => 0
  | p::ps => tests ps + probes key p (trim key score ps)

theorem insert_count (p : A) (qs : List A) : (insert key score p qs).length ≤ qs.length + 1 := by
  induction qs with
  | nil => exact Nat.le_refl 1
  | cons q qs ih =>
    rw [insert]
    split <;> simp only [List.length_cons] <;> omega

theorem trim_count (ps : List A) : (trim key score ps).length ≤ ps.length := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    exact Nat.le_trans (insert_count key score p _) (Nat.succ_le_succ ih)

theorem probes_le (p : A) (qs : List A) : probes key p qs ≤ qs.length := by
  induction qs with
  | nil => exact Nat.le_refl 0
  | cons q qs ih =>
    rw [probes,List.length_cons]
    split <;> omega

theorem tests_le (ps : List A) : tests key score ps ≤ ps.length * ps.length := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    have bound := Nat.le_trans (probes_le key p _) (trim_count key score ps)
    rw [tests,List.length_cons,Nat.succ_mul,Nat.mul_succ]
    omega

theorem filtered_tests (ok : A → Bool) {ps : List A} {u : Nat} (h : ps.length ≤ u) :
    tests key score (ps.filter ok) ≤ u * u := by
  have b := Nat.le_trans (List.length_filter_le ok _) h
  exact Nat.le_trans (tests_le _ _ _) (Nat.mul_le_mul b b)
end Orienteering.Frontier

namespace Orienteering.Prefix
open Grid Strip
variable {V : Type} (I : Instance V) [DecidableEq V]

def fillScans (a : V) (R : Rat) (A : List V) (x : V) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let ps := expand I a A (table I a R A x k)
    fillScans a R A x k + (ps.length +
      Frontier.tests (key I a R) (score I) (ps.filter (ok I a R)))

def stripScans (a b : V) (R : Rat) (i j : State V) : Nat :=
  let A := available I a i j
  let x := loc a b i
  let y := loc a b j
  fillScans I a R A x I.vertices.length +
    ((table I a R A x I.vertices.length).length +
      Frontier.tests (index I R) (score I) (eligible I a R A x y))

def stripBound (m w : Nat) :=
  let s := expandedBound m w
  let t := rowsBound m w
  m * (s + s*s) + (t + t*t)

theorem fill_bound {a : V} {R : Rat} {w : Nat} (bound : LocalSize I a R w)
    {A : List V} (small : A.length ≤ I.vertices.length) (x : V) (k : Nat) :
    fillScans I a R A x k ≤
      let s := expandedBound I.vertices.length w
      k * (s + s*s) := by
  induction k with
  | zero => simp [fillScans]
  | succ k ih =>
    have n := expansion_size I bound small x k
    dsimp only at *
    rw [fillScans,Nat.succ_mul]
    exact Nat.add_le_add ih (Nat.add_le_add n (Frontier.filtered_tests _ _ _ n))

theorem strip_bound {a : V} {R : Rat} {w : Nat} (bound : LocalSize I a R w)
    (b : V) (i j : State V) :
    stripScans I a b R i j ≤ stripBound I.vertices.length w := by
  have small : (available I a i j).length ≤ I.vertices.length := List.length_filter_le _ _
  have n := rows_le I bound (available I a i j) (loc a b i) I.vertices.length
  exact Nat.add_le_add (fill_bound I bound small _ _)
    (Nat.add_le_add n (Frontier.filtered_tests _ _ _ n))

theorem strip_lower (a b : V) :
    ∃ R ∈ radii I, 2^(I.vertices.length - 1) ≤ stripScans I a b R .start .finish := by
  obtain ⟨R,m,le⟩ := large_table I a
  exact ⟨R,m,Nat.le_trans le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))⟩
end Orienteering.Prefix
