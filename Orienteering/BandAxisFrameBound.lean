import Orienteering.BandAxisPrepareFixed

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

variable {a₀ b₀ : V} {L : DP.Labels V} {nn : 0 ≤ β}
  {i j N : Nat} {u : Query V} {v₀ : Proposal V} {book : Book V}

open Growth.Meter
variable {G : DP.Graph V} {net : Program.Network V} {row₀ : DP.Entry V}
    {rows : List (DP.Entry V)} {arcs : List (DP.Arc V)} {h₀ R : Rat}

variable {ports : List (Port V)} {offers : List (Proposal V)} {ex : List (Proposal V)}
    {qs₀ : List (Query V)} {d₀ : Draft V} {p₀ : Port V}


theorem frame_le (I : Instance V) (a b : V) (os : List (Proposal V))
    (cap : (borders I a b ++ ports).length+2 ≤ k) :
    (frame I a b ports os).work ≤ frameCost I.vertices.length k := by
  let N := I.vertices.length
  let ids := List.range ((borders I a b ++ ports).length+2)
  have states := Strip.states_le I
  have pairs := Strip.pair_size I
  have num : ids.length ≤ k := by unfold ids; rw [List.length_range]; exact cap
  have all : (borders I a b ++ ports).length ≤ k := by omega
  have part : ports.length ≤ k := by rw [List.length_append] at all; omega
  have jumps := Nat.mul_le_mul_left 16 (Nat.add_le_add_right (Nat.add_le_add states part) 1)
  have s := Nat.mul_le_mul_left 32 (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_left states (N+1+N*N)) all) 2)
  let f := fun i =>
    let u := readPort I a b (borders I a b ++ ports) i
    (⟨ids.map (fun j => Proposal.mk i j (.walk u.out.vertex [])),
      u.work+8*ids.length+4⟩ : Result _)
  have nodes : Fits (collect f ids) (repeated k (4*(k+1)+8*k+4)) := by
    apply fits_collect num
    intro i _
    refine ⟨Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_left 4 (Nat.add_le_add_right all 1)) (Nat.mul_le_mul_left 8 num)) 4,?_⟩
    simp only [f,List.length_map]
    omega
  simp only [frame,walk_out,List.length_map]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add s ?_) ?_) nodes.work)
    (Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.add_le_add pairs nodes.size) 1))
  · exact Nat.le_trans (Meter.walk_work _ _ (m := 16*(N+1)) (fun _ _ => Nat.le_refl _))
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ states) _)
  · exact Nat.le_trans (Meter.walk_work _ _ (m := 16*(Strip.space N+k+1)) (fun _ _ => jumps))
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ pairs) _)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
