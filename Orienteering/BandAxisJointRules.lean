import Orienteering.BandAxisPieceTest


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
    {rows : List (DP.Entry V)} {arcs₀ : List (DP.Arc V)} {h₀ R : Rat}

open Discount.Recovery
variable {blocks : List (Discount.Block V)} {z₀ : Zone V} {tree : Wood V} {fee₀ : V × V → Rat}
    {N₀ K₀ P₀ : Nat} {j₀ : Group V}

variable {t₀ : Trip V} {ps₀ : List (Trip V)}

variable {u₁ u₂ : Motion V} {C : Nat}


variable {F : Type} {r₁ : Reserve.Ring V} {s₁ : Reserve.Slice V} {b₁ : Discount.Block V}
  {rs₁ : List (Reserve.Ring V)} {base : V → Bool}

variable {ds₁ : List F} {f₁ : F → Result Bool} {e₁ : V × V} {gap : Gap.Slot V}
    {gs : List (Gap.Slot V)} {fs : List (Frame V)} {s : State V} {ok : V × V → Bool}

open Wood.Measure

open Virtual
variable {flags levels : List (V → Bool)} {predicate : V → Bool}
  {r₀ : Growth.Record V} {f₀ f' : Wood V} {pair₀ : Pairs V × Pairs V}



variable {s₀ : Growth.Record V} {f₂ : Wood V} {g₁ : List (Frame V)}


/-- Intersect the two lists in the order used by jointRules, including
ties. Both families of deactivated blocks are tested on the intersection. -/
def matchingRules (I : Instance V) (f g : Growth.Record V) (j : Nat) :=
  let left := blockList I f.periods f.last
  let right := blockList I g.periods g.last
  let w := setupWork f.periods.length I.vertices.length+
    setupWork g.periods.length I.vertices.length
  let a := sharedBlocks I j right left
  let b := pieceList I j (Growth.candidates g.periods) (Growth.candidates f.periods) a.out
  (⟨b.out,w+a.work+b.work+12*(f.periods.length+g.periods.length+1)⟩ : Result _)

theorem joint_eq (I : Instance V) (f g : Growth.Record V) (j : Nat) :
    (matchingRules I f g j).out = commonRules I g.periods g.last f.periods f.last := by
  simp only [matchingRules,shared_blocks_eq,pieceList,select_out,part_check_eq,commonRules,commonList]

def jointRate (n j : Nat) :=
  setupWork n n+setupWork n n+sharedRate n j+pieceRate n j+12*(n+n+1)

theorem joint_le (a : ForestSize I b r₀.periods n) (d : ForestSize I b s₀.periods n) (j : Nat) :
    (matchingRules I r₀ s₀ j).work ≤ jointRate n j ∧
      (matchingRules I r₀ s₀ j).out.length ≤ (s₀.periods.length+1)*I.vertices.length := by
  refine ⟨?_,by rw [joint_eq]; exact commonRules_size ..⟩
  have c : (blockList I r₀.periods r₀.last).length ≤ n := by rw [blockList_size]; exact a.blocks
  have e : (blockList I s₀.periods s₀.last).length ≤ n := by rw [blockList_size]; exact d.blocks
  have k := shared_blocks_le a.vertices e c j
  have h (fs : List (Frame V)) (s : fs.length ≤ n) :
      (Growth.candidates fs).length ≤ n := Nat.le_trans (List.length_filterMap_le ..) s
  have t := piece_list_le a.vertices (h _ d.frames) (h _ a.frames) k.2 j
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (init_le a.vertices a.frames) (init_le d.vertices d.frames)) k.1) t)
    (Nat.mul_le_mul_left 12 (Nat.succ_le_succ (Nat.add_le_add a.frames d.frames)))

theorem joint_rate_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => jointRate (f N) (g N) :=
  let a := block_setup_poly p
  (((a.plus a).plus (shared_rate_poly p q)).plus (piece_rate_poly p q)).plus
    ((constant 12).times ((p.plus p).plus (constant 1)))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
