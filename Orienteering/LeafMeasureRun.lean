import Orienteering.LeafRecursion
 
namespace Orienteering.Growth.Param.Wood.Measure
open Prune Meter
variable {V : Type} [DecidableEq V] {I : Instance V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {n k m h b j : Nat}

/-- Both the survivor set and the ordered deletions can be produced
by a single outer scan when the rule lists coincide. -/
def evaluate (j : Nat) (I : Instance V) (f : Wood V) (bs ps : List (V → Bool))
    (xs : List V) : Nat → Result (List V × List V)
  | 0 => ⟨(xs,[]),2⟩
  | k+1 =>
    let c := first (leaf j f.links xs) ps
    match c.out with
    | none => ⟨(xs,[]),c.work+3⟩
    | some p =>
      let l := peel j I f bs ps xs p I.vertices.length
      let t := evaluate j I f bs ps (dropSet xs p) k
      ⟨(t.out.1,l.out ++ t.out.2),
        c.work + spanWork xs.length (j+3) + 3*l.out.length + l.work + 10 + t.work⟩

theorem evaluate_eq (j : Nat) (I : Instance V) (f : Wood V) (bs ps : List (V → Bool))
    (xs : List V) (k : Nat) :
    (evaluate j I f bs ps xs k).out =
      (sweep f.links ps xs k,removals I f bs ps xs k) := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    simp only [evaluate,first,select_out,leaf_out,removals,sweep]
    cases ps.filter (eligible f.links xs) with
    | nil => rfl
    | cons p ps =>
      simp only [List.head?_cons,peel_out,ih]
      rfl

def oneRound (n j : Nat) :=
  spanWork n (leafWork n j)+2 + spanWork n (j+3) + 3*n + peelLimit n j + 10

theorem evaluate_le (sizes : Sizes I f bs ps n) (hx : xs.length ≤ n) (j k : Nat) :
    (evaluate j I f bs ps xs k).work ≤ k*oneRound n j+2 := by
  induction k generalizing xs with
  | zero => simp [evaluate]
  | succ k ih =>
    have test : (first (leaf j f.links xs) ps).work ≤ spanWork n (leafWork n j)+2 :=
      Nat.add_le_add_right (select_work sizes.rules (leaf_work _ sizes.links hx j)) _
    have sc : spanWork xs.length (j+3) ≤ spanWork n (j+3) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hx) _
    rw [evaluate,Nat.succ_mul]
    cases (first (leaf j f.links xs) ps).out with
    | none =>
      simp only
      unfold oneRound
      omega
    | some p =>
      have hop := peel_le sizes hx j p I.vertices.length
      have len := Nat.le_trans (work_mass I f bs ps xs p I.vertices.length).2
        (Nat.le_trans (mass_le xs p) hx)
      have drop : (dropSet xs p).length ≤ n := Nat.le_trans (List.length_filter_le ..) hx
      have one : (first (leaf j f.links xs) ps).work + spanWork xs.length (j+3) +
          3*(peel j I f bs ps xs p I.vertices.length).out.length +
          (peel j I f bs ps xs p I.vertices.length).work + 10 ≤ oneRound n j := by
        rw [peel_out]
        exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add test sc) (Nat.mul_le_mul_left _ len)) hop) _
      have le := Nat.add_le_add one (ih drop)
      simp only
      omega

theorem sweep_size (f : Wood V) (ps : List (V → Bool)) (xs : List V) (k : Nat) :
    (sweep f.links ps xs k).length ≤ xs.length := by
  induction k generalizing xs with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [sweep]
    cases ps.filter (eligible f.links xs) with
    | nil => exact Nat.le_refl _
    | cons p ps => exact Nat.le_trans (ih _) (List.length_filter_le ..)

theorem removal_size (I : Instance V) (f : Wood V) (bs ps : List (V → Bool))
    (xs : List V) (k : Nat) :
    (removals I f bs ps xs k).length ≤ xs.length := by
  induction k generalizing xs with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [removals]
    cases ps.filter (eligible f.links xs) with
    | nil => exact Nat.zero_le _
    | cons p ps =>
      simp only [List.length_append]
      have sum : mass xs p + (dropSet xs p).length = xs.length := by
        clear ih
        induction xs with
        | nil => rfl
        | cons z xs ih =>
          unfold mass dropSet at ih ⊢
          cases a : p z <;> simp [a] at ih ⊢ <;> omega
      exact Nat.le_trans (Nat.add_le_add (work_mass I f bs _ xs p I.vertices.length).2
        (ih _)) (Nat.le_of_eq sum)

end Orienteering.Growth.Param.Wood.Measure
