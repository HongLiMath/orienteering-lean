import Orienteering.PackedReduction

namespace Orienteering.DP.Packed
open Growth.Meter
variable {V : Type} [DecidableEq V] {a b : V} {n m : Nat} {I : Instance V} {g : Graph V}

def readArcs (a b : V) : List (Arc V) → Result (List (Arc V))
  | [] => ⟨[],1⟩
  | e::es =>
    let p := shrink a b e.emit
    let q := readArcs a b es
    ⟨{ e with emit := p.out }::q.out,p.work+q.work+4⟩

theorem readArcs_out (a b : V) (es : List (Arc V)) :
    (readArcs a b es).out = es.map (edge a b) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [readArcs,ih,List.map_cons,shrink_out,edge]

theorem readArcs_le (I : Instance V) (a b : V) (es : List (Arc V)) :
    (readArcs a b es).work ≤ 1 + es.length*5 + payload es*(I.vertices.length+6) := by
  induction es with
  | nil => simp [readArcs,payload]
  | cons e es ih =>
    have := shrink_work I a b e.emit
    rw [readArcs,List.length_cons,Nat.succ_mul,payload,Nat.add_mul]
    unfold reads at this
    dsimp only
    omega

def readGraphs (a b : V) : List (Graph V) → Result (List (Graph V))
  | [] => ⟨[],1⟩
  | g::gs =>
    let p := readArcs a b g.edges
    let q := readGraphs a b gs
    ⟨{g with edges := p.out}::q.out,p.work+q.work+4⟩

theorem readGraphs_out (a b : V) (gs : List (Graph V)) :
    (readGraphs a b gs).out = gs.map (normalize a b) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [readGraphs,ih,List.map_cons,readArcs_out,normalize]

def prepared (a b : V) (gs : List (Graph V)) :=
  let first := readGraphs a b gs
  let second := batch a b first.out
  (⟨second.out,first.work+second.work⟩ : Result (List (List V)))

theorem prepared_eq (a b : V) (gs : List (Graph V)) :
    (prepared a b gs).out = gs.flatMap (listed a b) ∧
    (prepared a b gs).work = (readGraphs a b gs).work+(preprocessed a b gs).work := by
  simp only [prepared,readGraphs_out]
  exact ⟨answers a b gs,rfl⟩

end Orienteering.DP.Packed
