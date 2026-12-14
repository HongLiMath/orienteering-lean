import Orienteering.BandCommonRecords

namespace Orienteering.DP.Packed
open Growth.Meter
variable {V : Type} [DecidableEq V] {a b : V} {n m : Nat} {I : Instance V} {g : Graph V}

/-- Keep the last occurrence of each internal vertex.  Only the
already reduced suffix is scanned for a second occurrence. -/
def shrink (a b : V) : List V → Result (List V)
  | [] => ⟨[],1⟩
  | v::vs =>
    let t := shrink a b vs
    let out := if v = a ∨ v = b ∨ v ∈ t.out then t.out else v::t.out
    ⟨out,t.work+(t.out.length+6)⟩

theorem shrink_out (a b : V) (vs : List V) :
    (shrink a b vs).out = tidy a b vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [shrink,ih,tidy,mem_tidy]
    split <;> split <;> grind

theorem width (I : Instance V) (a b : V) (vs : List V) :
    (tidy a b vs).length ≤ I.vertices.length :=
  nodup_bound _ _ (tidy_proper a b vs).1 (fun {_} _ => I.complete _)

def reads (n k : Nat) := 1 + k*(n+6)

theorem shrink_work (I : Instance V) (a b : V) (vs : List V) :
    (shrink a b vs).work ≤ reads I.vertices.length vs.length := by
  induction vs with
  | nil => simp [shrink,reads]
  | cons v vs ih =>
    simp only [shrink,shrink_out,List.length_cons,reads,Nat.succ_mul] at *
    have := width I a b vs
    omega

theorem reduce_left (a b : V) (xs ys : List V) :
    tidy a b (tidy a b xs ++ ys) = tidy a b (xs++ys) := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    rw [tidy,List.cons_append,tidy]
    split
    · split
      · exact ih
      · simp only [List.mem_append] at *
        grind
    rw [List.cons_append,tidy,ih]
    simp only [List.mem_append,mem_tidy]
    split <;> split <;> grind

theorem reduce_right (a b : V) (xs ys : List V) :
    tidy a b (xs ++ tidy a b ys) = tidy a b (xs++ys) := by
  induction xs with
  | nil =>
    simpa using reduce_left a b ys []
  | cons x xs ih =>
    simp only [List.cons_append,tidy,List.mem_append,mem_tidy,ih]
    split <;> split <;> grind

end Orienteering.DP.Packed
