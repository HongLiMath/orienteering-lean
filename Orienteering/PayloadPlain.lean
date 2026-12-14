import Orienteering.PayloadReserve

namespace Orienteering.Growth.Completion.Payload
open DP Prune Param Restricted Restricted.Series
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s : State V}
  {x y z i j : V} {fs : List (Frame V)} {f w : Wood V} {b : Plan V}
  {xs ys vs : List V} {es H G : Pairs V} {l r η : Rat} {m n k h : Nat} {e : DP.Arc V}

open Discount Loops Virtual
variable {ts us rs : List (Trip V)} {p : Pairs V × Pairs V} {ms ns : Moves V}

variable {g limit : Rat}

def plainPaths (N : Nat) := ringEdges N 1 + ringEdges N 4

def plainSize (N : Nat) := capAt 1 1 N (plainPaths N)

theorem plain_end (lo : 0 ≤ l)
    (mem : e ∈ Loops.endpoints I A (plainPlan x y) (bareScheme g) l limit n k (plainLayout x y)) :
    e.emit.length ≤ plainSize I.vertices.length := by
  obtain ⟨ts,t,h⟩ := List.mem_flatMap.mp mem
  have bound : (arcs ts).length ≤ ringEdges I.vertices.length 1 := (pool_length t).2
  apply Nat.le_trans (ordinary lo h)
  apply mono_cap
  exact Nat.le_trans bound (Nat.le_add_right _ _)

theorem plain_between (lo : 0 ≤ l) (ord : l ≤ r)
    (mem : e ∈ Series.candidates I A (plainPlan x y) l r η limit m n k (plainLayout x y)) :
    e.emit.length ≤ plainSize I.vertices.length := by
  have h : Bounded (runChanges I A x l r limit n k (plainLayout x y))
      (plainPaths I.vertices.length) := by
    change Bounded [] _
    simp [Bounded]
  exact menu (b:=plainPlan x y) lo ord h (H:=[]) (Nat.zero_le _) mem

theorem plain_extra (lo : 0 ≤ l) (ord : l ≤ r)
    (mem : e ∈ extensions I A (plainPlan x y) (bareScheme g) l r η limit m n k
      (plainLayout x y)) : e.emit.length ≤ plainSize I.vertices.length := by
  obtain ⟨ts,t,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨us,u,h⟩ := List.mem_flatMap.mp h
  obtain ⟨rs,z,h⟩ := List.mem_flatMap.mp h
  let N := I.vertices.length
  have t₁ : (arcs ts).length ≤ ringEdges N 1 := (pool_length t).2
  have t₂ : (arcs us).length ≤ ringEdges N 1 := (pool_length u).2
  have t₃ : (arcs rs).length ≤ ringEdges N 4 := (bank_length z).2
  have seq : Bounded (Loops.sequence I A x l r limit n k (plainLayout x y) ts us)
      (ringEdges N 1) := by
    change Bounded (Loops.put [] ts ++ [] ++ Loops.put [] us) _
    rw [List.append_nil]
    exact append (mono (put_bound [] ts) (by simpa using t₁)) (mono (put_bound [] us) (by simpa using t₂))
  have h₁ := mono (augmented rs seq) (Nat.add_le_add_left t₃ (ringEdges N 1))
  exact menu (b:=plainPlan x y) lo ord h₁ (H:=arcs us)
    (Nat.le_trans t₂ (Nat.le_add_right _ _)) h

theorem plain_whole {js : List Job} (mem : e ∈ whole I A (plainPlan x y)
    (bareScheme g) η limit m n k js (plainLayout x y)) :
    e.emit.length ≤ plainSize I.vertices.length := by
  obtain ⟨⟨l,r⟩,edge,h⟩ := List.mem_flatMap.mp mem
  have cut := ordered_gap (top_nonnegative limit js) (neighbor_pair.mp edge)
  simp only [combined,List.mem_append] at h
  rcases h with ((a|a)|a)|a
  · exact plain_end cut.low a
  · exact plain_end (Rat.le_trans cut.low cut.order) a
  · exact plain_between cut.low cut.order a
  exact plain_extra cut.low cut.order a

end Orienteering.Growth.Completion.Payload
