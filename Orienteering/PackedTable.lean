import Orienteering.PackedChoose

namespace Orienteering.DP.Packed
open Growth.Meter
variable {V : Type} [DecidableEq V] {a b : V} {n m : Nat} {I : Instance V} {g : Graph V}

def step (a b : V) (g : Graph V) (e : Arc V) (ps : List (Entry V)) : Result (List (Entry V)) :=
  let t := shrink a b e.emit
  let z := grow a b {e with emit := t.out} ps
  let u := gather (ps++z.out) (keys g)
  ⟨u.out,t.work+z.work+u.work+ps.length+10*cells g+12⟩

theorem step_out (a b : V) (g : Graph V) (e : Arc V) (ps : List (Entry V)) :
    (step a b g e (ps.map (row a b))).out = (trim g (expand e ps)).map (row a b) := by
  have rowEq := grow_out a b e ps
  unfold edge at rowEq
  simp only [step,shrink_out,rowEq,← List.map_append,gather_out]
  rfl

def limit (n u : Nat) := 1 + (1+u*(pushBound n+4)) +
  (1+u*(5+(u+u)*8)) + u+10*u+12

theorem step_le (I : Instance V) (a b : V) (g : Graph V) (e : Arc V)
    (ps : List (Entry V)) (sz : ps.length ≤ cells g) :
    (step a b g e (ps.map (row a b))).work ≤
      limit I.vertices.length (cells g) + e.emit.length*(I.vertices.length+6) := by
  have rep := grow_out a b e ps
  have size : (grow a b (edge a b e) (ps.map (row a b))).out.length ≤ cells g := by
    rw [rep,List.length_map,List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) sz
  have ub := Nat.mul_le_mul (key_count g)
    (Nat.add_le_add_left (Nat.mul_le_mul_right 8 (Nat.add_le_add sz size)) 5)
  have work := grow_le I a b e ps
  have more := Nat.mul_le_mul_right (pushBound I.vertices.length+4) sz
  have initial := shrink_work I a b e.emit
  unfold edge at ub work
  simp only [step,shrink_out,gather_work,List.length_append,List.length_map,limit]
  unfold reads at initial
  omega

def evaluate (a b : V) (g : Graph V) : List (Arc V) → Result (List (Entry V))
  | [] => ⟨[start g],1⟩
  | e::es =>
    let t := evaluate a b g es
    let z := step a b g e t.out
    ⟨z.out,t.work+z.work⟩

theorem evaluate_out (a b : V) (g : Graph V) (es : List (Arc V)) :
    (evaluate a b g es).out = (table g es).map (row a b) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [evaluate,ih,step_out,table]

theorem evaluate_le (I : Instance V) (a b : V) (g : Graph V) (es : List (Arc V)) :
    (evaluate a b g es).work ≤ 1 + es.length*limit I.vertices.length (cells g) +
      payload es*(I.vertices.length+6) := by
  induction es with
  | nil => simp [evaluate,payload]
  | cons e es ih =>
    have le := step_le I a b g e (table g es) (table_size g es)
    simp only [evaluate,evaluate_out,List.length_cons,payload,Nat.succ_mul,Nat.add_mul]
    omega

end Orienteering.DP.Packed
