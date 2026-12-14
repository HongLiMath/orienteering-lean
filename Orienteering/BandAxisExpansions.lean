import Orienteering.BandAxisRuleTails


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




def expandRows (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V))
    (s : State V) (j : Nat) (xs : List V) :=
  let c := blockList I fs s
  charged (setupWork fs.length I.vertices.length)
    (collect (fun p => releaseAll I b fs s j xs [p]) c)

def expandBlocksAt (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V))
    (s : State V) (j : Nat) :=
  allBlocks I fs s j (expandRows I b fs s j)

theorem expansions_eq (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V))
    (s : State V) (j : Nat) :
    (expandBlocksAt I b fs s j).out = Return.expansions I b fs s := by
  simp only [expandBlocksAt,all_blocks_eq,expandRows,charged,collect_out,
    release_all_eq,Return.expansions]

def releaseRate (n j : Nat) := chainRate n (oneRate n j)
def expansionRate (n j : Nat) :=
  allBlocksRate n j (setupWork n n+repeated n (releaseRate n j)+4)

theorem expansions_le (w : ForestSize I b fs n) (more : fs.length+1 ≤ n) (s : State V)
    (j : Nat) : Fits (expandBlocksAt I b fs s j) (expansionRate n j) := by
  have k : (blockList I fs s).length ≤ n := by rw [blockList_size]; exact w.blocks
  refine all_blocks_le w s j (fun xs hx => ?_)
  exact charge_le (init_le w.vertices w.frames)
    (fits_collect k (fun p _ => release_all_le (flags := [p]) w hx more s j))

theorem release_rate_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => releaseRate (f N) (g N) :=
  chain_rate_poly p (one_rate_poly p q)

theorem expansion_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => expansionRate (f N) (g N) :=
  all_blocks_poly p q (((block_setup_poly p).plus
    (repeated_poly p (release_rate_poly p q))).plus (constant 4))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
