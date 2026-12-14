import Orienteering.BandAxisAllFlows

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


theorem switching (lt : ts ∈ pool I A cfg l) (rt : us ∈ pool I A cfg r)
    (mem : rs ∈ bank I A cfg l r) (lo : 0 ≤ l) (ord : l ≤ r)
    (b : Completion.Plan V) (η limit : Rat) (m n p : Nat) (d : Layout V) :
    (withLoops I A b l r η limit m n p d ts us rs).length ≤
      switchCount I.vertices.length d.units d.groups.length d.transitions.length m
        cfg.small cfg.large := by
  let ms := Loops.sequence I A b.x l r limit n p d ts us
  let H := endpoint I A r limit n p d us
  have path := (all_sizes I A b.x r l limit n p d).1
  have edit := (all_sizes I A b.x l r limit n p d).2
  obtain ⟨l₁,l₂⟩ := pool_length lt
  obtain ⟨r₁,r₂⟩ := pool_length rt
  have upper : H.length ≤ height I.vertices.length d.units d.transitions.length cfg.small := by
    unfold H
    rw [endpoint,List.length_append]
    exact Nat.add_le_add path r₂
  have both : ms.length ≤ changes I.vertices.length d.units d.groups.length cfg.small := by
    simp only [ms,Loops.sequence,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_trans (put_size ..) (Nat.add_le_add l₂ l₁))
      edit) (Nat.le_trans (put_size ..) (Nat.add_le_add r₂ r₁))
  have sz := (options_size I A b lo ord η m rs ms H).1
  obtain ⟨eq,arcs⟩ := bank_length mem
  rw [eq] at sz
  have fac := Nat.add_le_add_left (Nat.mul_le_mul_left (2^cfg.large)
    (Nat.add_le_add_right (Nat.add_le_add_right arcs cfg.large) 1)) 2
  exact Nat.le_trans sz (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul both fac)) (table_mono upper _ _))

theorem adjacent (I : Instance V) (A : V → Bool) (b : Completion.Plan V) (cfg : Scheme V)
    (lo : 0 ≤ l) (ord : l ≤ r) (η limit : Rat) (m n p : Nat) (d : Layout V) :
    (combined I A b cfg l r η limit m n p d).length ≤
      combinedBound I.vertices.length d.units d.groups.length d.transitions.length m
        cfg.small cfg.large := by
  have hi := Rat.le_trans lo ord
  simp only [combined,List.length_append]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (endpoint_bound I A b cfg lo limit n p d).1 (endpoint_bound I A b cfg hi limit n p d).1)
    (options I A b lo ord η limit m n p d)) ?_
  refine Nat.le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ (pool_bound I A cfg lo))
  intro ts mt
  refine Nat.le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ (pool_bound I A cfg hi))
  intro us mu
  refine Nat.le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ (bank_bound I A cfg lo hi))
  exact fun _ mem => switching mt mu mem lo ord b η limit m n p d

theorem all_prices (I : Instance V) (A : V → Bool) (b : Completion.Plan V)
    (cfg : Scheme V) (η limit : Rat) (m n p : Nat) (js : List Job) (d : Layout V) :
    (whole I A b cfg η limit m n p js d).length ≤
      (grid js limit η m).length * combinedBound I.vertices.length d.units
        d.groups.length d.transitions.length m cfg.small cfg.large := by
  refine Nat.le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ (neighbor_length _))
  rintro ⟨l,r⟩ mem
  have cut := ordered_gap (top_nonnegative limit js) (neighbor_pair.mp mem)
  exact adjacent I A b cfg cut.low cut.order η limit m n p d

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
