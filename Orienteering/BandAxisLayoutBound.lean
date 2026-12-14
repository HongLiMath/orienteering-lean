import Orienteering.BandAxisSpokeSize

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Evaluation
open Poly
variable {A : V → Bool} {l r lam : Rat} {p q k h : Nat} {ps : List (Part V)}
  {ts us rs : List (Trip V)} {w : Guess V} {c : Parameters} {cfg : Scheme V}
  {b : Completion.Plan V} {e : DP.Arc V} {ms ns : Moves V}

variable {sol alt : Group V → List (Trip V)} {rng : Group V → V}
  {jobs : List (Group V)} {Q J T : Nat} {xs ys : List V}


omit [DecidableEq V] in
theorem weight_join (ts us : List (Trip V)) : weight (ts++us) = weight ts + weight us := by
  simp only [weight,arcs,List.flatMap_append,List.length_append]
  omega

omit [DecidableEq V] in
theorem arc_weight (jobs : List (Group V)) (sol : Group V → List (Trip V)) :
    (Batch.allArcs jobs sol).length ≤ weight (Batch.unionPaths jobs sol) :=
  Nat.le_add_right ..

omit [DecidableEq V] in
theorem shift_bound (rng : Group V → V) (sol alt : Group V → List (Trip V)) (jobs : List (Group V)) :
    Payload.Bounded (shift rng sol alt jobs)
      (weight (Batch.unionPaths jobs sol)+weight (Batch.unionPaths jobs alt)) := by
  induction jobs with
  | nil => simp [Payload.Bounded,shift]
  | cons j jobs ih =>
    rw [shift]
    simp only [Batch.unionPaths,List.flatMap_cons,weight_join] at ih ⊢
    refine Payload.append (Payload.lift _ (connect_le _ _ _) ?_) (Payload.lift _ ih ?_)
    · intro es k
      rw [List.length_append]
      have := arc_weight jobs sol
      unfold Batch.unionPaths at this
      omega
    intro es k
    rw [List.length_append]
    have : (arcs (alt j)).length ≤ weight (alt j) := Nat.le_add_right ..
    omega

def load (d : Layout V) (sol : Group V → List (Trip V)) :=
  weight (Batch.unionPaths d.groups sol)+d.transitions.length

omit [DecidableEq V] in
theorem edges_le (d : Layout V) (sol : Group V → List (Trip V)) :
    (d.edges sol).length ≤ load d sol := by
  rw [Layout.length_edges]
  exact Nat.add_le_add_right (arc_weight _ _) _

omit [DecidableEq V] in
theorem per_change (rng : Group V → V) (sol alt : Group V → List (Trip V)) (d : Layout V) :
    Payload.Bounded (d.changes rng sol alt) (load d sol + load d alt) := by
  induction d with
  | stop => simp [Payload.Bounded,Layout.changes]
  | gap _ _ ih => exact ih
  | win _ jobs es _ _ d ih =>
    rw [Layout.changes]
    refine Payload.append (Payload.lift _ (shift_bound _ _ _ _) ?_) (Payload.lift _ ih ?_)
    · intro cs k
      have := edges_le d sol
      simp only [List.length_append,load,Layout.groups,Layout.transitions,
        Batch.unionPaths,List.flatMap_append,weight_join] at this k ⊢
      omega
    intro cs k
    have := arc_weight jobs alt
    simp only [List.length_append,load,Layout.groups,Layout.transitions,
      Batch.unionPaths,List.flatMap_append,weight_join] at this k ⊢
    omega

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
