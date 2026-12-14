import Orienteering.PackedSink

namespace Orienteering.DP.Packed
open Growth.Meter
variable {V : Type} [DecidableEq V] {a b : V} {n m : Nat} {I : Instance V} {g : Graph V}

def normalize (a b : V) (g : Graph V) : Graph V :=
  {g with edges := g.edges.map (edge a b)}

theorem stable (a b : V) (e : Arc V) : edge a b (edge a b e) = edge a b e := by
  have id := reduce_left a b e.emit []
  simp only [List.append_nil] at id
  simp only [edge,id]

theorem step_same (a b : V) (e : Arc V) (g : Graph V) (ps : List (Entry V)) :
    (step a b (normalize a b g) (edge a b e) ps).out = (step a b g e ps).out := by
  have id := stable a b e
  simp only [step,shrink_out]
  change (gather (ps ++ (grow a b (edge a b (edge a b e)) ps).out) (keys g)).out =
    (gather (ps ++ (grow a b (edge a b e) ps).out) (keys g)).out
  rw [id]

theorem same (a b : V) (g : Graph V) (es : List (Arc V)) :
    (evaluate a b (normalize a b g) (es.map (edge a b))).out =
      (evaluate a b g es).out := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,evaluate,ih,step_same]

theorem run_same (a b : V) (g : Graph V) :
    (run a b (normalize a b g)).out = listed a b g := by
  rw [← run_eq]
  simp only [run]
  change (gather (evaluate a b (normalize a b g) (g.edges.map (edge a b))).out
    ((List.range (g.cap+1)).map (fun j => (g.sink,j)))).out.map Entry.path = _
  rw [same]

def preprocessed (a b : V) (gs : List (Graph V)) :=
  batch a b (gs.map (normalize a b))

theorem answers (a b : V) (gs : List (Graph V)) :
    (preprocessed a b gs).out = gs.flatMap (listed a b) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    unfold preprocessed at *
    rw [List.map_cons,batch,List.flatMap_cons]
    simp only [run_same,ih]

theorem payload_bound (I : Instance V) (a b : V) (gs : List (Arc V)) :
    payload (gs.map (edge a b)) ≤ gs.length*I.vertices.length := by
  induction gs with
  | nil => simp [payload]
  | cons e gs ih =>
    rw [List.map_cons,payload,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (width I a b e.emit)

end Orienteering.DP.Packed
