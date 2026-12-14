import Orienteering.BandAxisLayoutBound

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


def pathCap (N Q T : Nat) := Q*N + 2*Q + T

def editCap (N Q T small : Nat) := 2*pathCap N Q T + ringEdges N small

def outputCap (N Q T small large : Nat) := editCap N Q T small + ringEdges N large

theorem peak (I : Instance V) (A : V → Bool) (l limit : Rat) (n p : Nat) (d : Layout V) :
    load d (Batch.solveGroup I A l limit n p) ≤
      pathCap I.vertices.length d.units d.transitions.length := by
  obtain ⟨cnt,le⟩ := batch_size I A l limit n p d.groups
  unfold load weight
  rw [cnt]
  exact Nat.add_le_add_right (Nat.add_le_add_right le _) _

theorem changing (I : Instance V) (A : V → Bool) (x : V)
    (l r limit : Rat) (n p : Nat) (d : Layout V) :
    Payload.Bounded (runChanges I A x l r limit n p d)
      (2*pathCap I.vertices.length d.units d.transitions.length) := by
  rw [Nat.two_mul]
  exact Payload.mono (per_change _ _ _ _) (Nat.add_le_add (peak ..) (peak ..))

theorem with_pool (mem : ts ∈ pool I A cfg l) (limit : Rat) (n p : Nat) (d : Layout V) :
    (endpoint I A l limit n p d ts).length ≤
      editCap I.vertices.length d.units d.transitions.length cfg.small := by
  rw [endpoint,List.length_append]
  exact Nat.add_le_add (Nat.le_trans (edges_le _ _) (Nat.le_trans
    (peak ..) (Nat.le_mul_of_pos_left _ (by decide)))) (pool_length mem).2

theorem edit_size (left : ts ∈ pool I A cfg l) (right : us ∈ pool I A cfg r)
    (x : V) (limit : Rat) (n p : Nat) (d : Layout V) :
    Payload.Bounded (Loops.sequence I A x l r limit n p d ts us)
      (editCap I.vertices.length d.units d.transitions.length cfg.small) := by
  apply Payload.append
  · apply Payload.append
    · exact Payload.mono (Payload.put_bound _ ts) (by
        simpa only [endpoint,List.length_append] using with_pool left limit n p d)
    exact Payload.mono (changing _ _ _ _ _ _ _ _ _) (Nat.le_add_right ..)
  exact Payload.mono (Payload.put_bound _ us) (by
    simpa only [endpoint,List.length_append] using with_pool right limit n p d)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
