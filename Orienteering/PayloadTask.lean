import Orienteering.PayloadSwap

namespace Orienteering.Growth.Completion.Payload
open DP Prune Param Restricted Restricted.Series
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s : State V}
  {x y z i j : V} {fs : List (Frame V)} {f w : Wood V} {b : Plan V}
  {xs ys vs : List V} {es H G : Pairs V} {l r η : Rat} {m n k h : Nat} {e : DP.Arc V}

open Discount Loops Virtual
variable {ts us rs : List (Trip V)} {p : Pairs V × Pairs V} {ms ns : Moves V}

open Discount.Landmark Landmarks
variable {task : Landmarks.Task V} {d : Settings V} {u v a t : V} {D B R : Rat}
  {c : Config} {q : Guess V} {w₁ w₂ : Landmark.Proposal V}

theorem moved (cnt : Landmarks.Counts I task h) (lo : 0 ≤ l) (ord : l ≤ r) :
    Bounded (movesAt I task.fixed l r task.width task.goal task.u task.v task.marks
      task.pairs task.samples) (7*h) := by
  intro p mem
  obtain ⟨w₁,m₁,tail⟩ := List.mem_flatMap.mp mem
  obtain ⟨w₂,m₂,q⟩ := List.mem_flatMap.mp tail
  have left := (units_bound _ (cnt l lo)).2 w₁ m₁
  have right := (units_bound _ (cnt r (Rat.le_trans lo ord))).2 w₂ m₂
  exact transit_bound I (task.jobData I l) r task.diam task.goal left right p q

theorem ends (cnt : Landmarks.Counts I task h) (lo : 0 ≤ l) (mem : e ∈ task.ends I l) :
    e.emit.length ≤ capAt task.plan.n task.plan.gaps.length I.vertices.length (7*h) := by
  obtain ⟨f,m,hit⟩ := List.mem_flatMap.mp mem
  have le := cnt.small lo m
  exact Nat.le_trans (ordinary (b:=reroute task.plan (task.paths I l f)) lo hit)
    (mono_cap _ _ _ (Nat.le_trans le (by omega)))

theorem all {js : List Job} {limit : Rat} (cnt : Landmarks.Counts I task h)
    (mem : e ∈ task.all I js limit η m) :
    e.emit.length ≤ capAt task.plan.n task.plan.gaps.length I.vertices.length (7*h) := by
  obtain ⟨⟨l,r⟩,edge,w⟩ := List.mem_flatMap.mp mem
  have cut := ordered_gap (top_nonnegative limit js) (neighbor_pair.mp edge)
  have rp := Rat.le_trans cut.low cut.order
  rcases List.mem_append.mp w with z|z
  · exact (List.mem_append.mp z).elim (ends cnt cut.low) (ends cnt rp)
  rcases List.mem_append.mp z with z|z
  · exact offered cut.low (moved cnt cut.low cut.order) z
  obtain ⟨f,m,hit⟩ := List.mem_flatMap.mp z
  have le := cnt.small rp m
  exact Nat.le_trans (table (b:=reroute task.plan (task.paths I r f)) cut.low cut.order hit)
    (mono_cap _ _ _ (Nat.le_trans le (by omega)))

end Orienteering.Growth.Completion.Payload
