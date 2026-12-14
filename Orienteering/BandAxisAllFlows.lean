import Orienteering.BandAxisFlowBounds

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


theorem batch_size (I : Instance V) (A : V → Bool) (l limit : Rat) (n p : Nat)
    (jobs : List (Group V)) :
    let f := Batch.solveGroup I A l limit n p
    (Batch.unionPaths jobs f).length = (jobs.flatMap Group.qs).length ∧
    (Batch.allArcs jobs f).length ≤ (jobs.flatMap Group.qs).length*I.vertices.length := by
  intro f
  have eq : (Batch.unionPaths jobs f).length = (jobs.flatMap Group.qs).length := by
    induction jobs with
    | nil => rfl
    | cons j jobs ih =>
      change (f j ++ Batch.unionPaths jobs f).length = _
      rw [List.length_append,ih,List.flatMap_cons,List.length_append]
      exact congrArg (· + _) (group_size I A l limit n p j).1
  refine ⟨eq,?_⟩
  rw [← eq]
  apply flat_bound
  intro t mem
  obtain ⟨j,_,m⟩ := List.mem_flatMap.mp mem
  exact (group_size I A l limit n p j).2 t m

theorem all_sizes (I : Instance V) (A : V → Bool) (x : V)
    (l r limit : Rat) (n p : Nat) (d : Layout V) :
    (runPaths I A l limit n p d).length ≤ d.units*I.vertices.length+d.transitions.length ∧
    (runChanges I A x l r limit n p d).length ≤
      2*(d.units*I.vertices.length)+2*d.units+d.groups.length := by
  obtain ⟨u,v⟩ := batch_size I A l limit n p d.groups
  obtain ⟨a,b⟩ := batch_size I A r limit n p d.groups
  simp only [runPaths,runChanges,Layout.units,Layout.length_edges,Layout.changes_size]
  omega

theorem options (I : Instance V) (A : V → Bool) (b : Completion.Plan V) (lo : 0 ≤ l)
    (ord : l ≤ r) (η limit : Rat) (m n p : Nat) (d : Layout V) :
    (Series.candidates I A b l r η limit m n p d).length ≤
      Series.count I.vertices.length d.units d.groups.length d.transitions.length m := by
  have a := (all_sizes I A b.x l r limit n p d).2
  have h := (all_sizes I A b.x r l limit n p d).1
  exact Nat.le_trans (Series.menu_size I A b lo ord η m _ _).1
    (Nat.add_le_add (Nat.mul_le_mul_right _ a) (table_mono h _ _))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
