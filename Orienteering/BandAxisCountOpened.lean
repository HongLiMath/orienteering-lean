import Orienteering.BandAxisFractionRun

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

open Discount.Recovery
variable {blocks : List (Discount.Block V)} {z₀ : Zone V} {tree : Wood V} {fee₀ : V × V → Rat}
    {N₀ K₀ P₀ : Nat} {j₀ : Group V}

open Discount.Recovery.Rounding
variable {E : Type} [DecidableEq E] {keys : List E} {s₁ : Discount.State V E}


/-- Opening an invalid block can terminate early. Even when no
balance certificate is available, every appended bridge uses the
fuel bound of the tree traversal. -/
theorem opened_length (hi : I.vertices.length ≤ n) (ht : tree.links.length ≤ n)
    (j : Nat) (bs : List (Discount.Block V)) (es : Pairs V) :
    (expandBlocks j I tree es bs).out.length ≤ es.length+bs.length*n := by
  induction bs generalizing es with
  | nil => simp [expandBlocks]
  | cons b bs ih =>
    rw [expandBlocks,List.length_cons,Nat.succ_mul bs.length n]
    dsimp only
    split
    · rename_i x y _ _
      have u := (Rounding.follow_le hi ht x y I.vertices.length).1
      specialize ih (es ++ (followTree I tree x y I.vertices.length).out)
      rw [List.length_append] at ih
      dsimp only
      omega
    dsimp only; omega

theorem opened_size (hi : I.vertices.length ≤ n) (ht : tree.links.length ≤ n)
    (s : Rounding.Size n 0 s₁) (ends : E → V × V) (j : Nat) :
    (expandBlocks j I tree (Discount.selected ends s₁.es s₁.w) s₁.top).out.length ≤ n+n*n := by
  have tops : s₁.top.length ≤ n := s.remaining
  have len : (Discount.selected ends s₁.es s₁.w).length ≤ n := by
    rw [Discount.selected,List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) s.keys
  exact Nat.le_trans (opened_length hi ht j _ _) (Nat.add_le_add len (Nat.mul_le_mul_right _ tops))

theorem rounded_size (hi : I.vertices.length ≤ n) (ht : tree.links.length ≤ n)
    (fuel : 2*(blocks.length+keys.length)+1 ≤ n) (j : Nat) (d : V × V → Rat)
    (ends : E → V × V) (v : Rat) :
    (roundFlow n j I tree d ends keys blocks v).out.length ≤ n+n*n := by
  have start : Rounding.Size n (2*(blocks.length+keys.length)+1)
      (⟨keys,blocks,[],fun _ => v⟩ : Discount.State V E) :=
    ⟨by dsimp; omega,by dsimp; omega,by simp [fuel],.inl ⟨_,rfl⟩⟩
  obtain ⟨s,_⟩ := Rounding.process_le I ends (fun e => d (ends e)) start j
  exact opened_size hi ht s ends j

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
