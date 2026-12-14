import Orienteering.PackedTable

namespace Orienteering.DP.Packed
open Growth.Meter
variable {V : Type} [DecidableEq V] {a b : V} {n m : Nat} {I : Instance V} {g : Graph V}

omit [DecidableEq V] in
theorem with_node (v : Nat) (ps : List (Entry V)) (ks : List Nat) :
    ((ks.map (fun j => (v,j))).filterMap (fun k => choose k ps)) =
    ks.filterMap (fun j => choose (v,j) ps) := by
  induction ks with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.filterMap_cons,ih]

def run (a b : V) (g : Graph V) : Result (List (List V)) :=
  let ps := evaluate a b g g.edges
  let ks := (List.range (g.cap+1)).map (fun j => (g.sink,j))
  let t := gather ps.out ks
  ⟨t.out.map Entry.path,ps.work+t.work+10*(g.cap+1)+6⟩

theorem run_eq (a b : V) (g : Graph V) :
    (run a b g).out = listed a b g := by
  simp only [run,evaluate_out,gather_out,with_node,List.map_map,listed,sinkRows]
  rfl

def schema (n u e k : Nat) :=
  1 + e*limit n u + (1+k*(5+u*8))+10*k+6

theorem run_le (I : Instance V) (a b : V) (g : Graph V) :
    (run a b g).work ≤
    schema I.vertices.length (cells g) g.edges.length (g.cap+1) +
      payload g.edges*(I.vertices.length+6) := by
  have le := evaluate_le I a b g g.edges
  have us := Nat.mul_le_mul_left (g.cap+1)
    (Nat.add_le_add_left (Nat.mul_le_mul_right 8 (table_size g g.edges)) 5)
  simp only [run,gather_work,evaluate_out,List.length_map,List.length_range,schema,cells] at le ⊢
  omega

def batch (a b : V) : List (Graph V) → Result (List (List V))
  | [] => ⟨[],1⟩
  | g::gs =>
    let p := run a b g
    let q := batch a b gs
    ⟨p.out++q.out,p.work+q.work+p.out.length+4⟩

theorem batch_eq (a b : V) (gs : List (Graph V)) :
    (batch a b gs).out = gs.flatMap (listed a b) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [batch,ih,run_eq,List.flatMap_cons]

end Orienteering.DP.Packed
