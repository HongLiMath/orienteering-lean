import Orienteering.BandAxisPhases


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




def listBlocks (I : Instance V) (fs : List (Frame V)) (s : State V) (j : Nat) :=
  charged (setupWork fs.length I.vertices.length)
    (Meter.walk (fun p : V → Bool => selectAll (fun x : V => ⟨p x,j⟩) I.vertices)
      (blockList I fs s))

omit [DecidableEq V] in
theorem init_le (hi : I.vertices.length ≤ n) (hf : fs.length ≤ n) :
    setupWork fs.length I.vertices.length ≤ setupWork n n :=
  Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ hf))
    (Nat.succ_le_succ hi)) _

theorem list_blocks_eq (I : Instance V) (fs : List (Frame V)) (s : State V) (j : Nat) :
    (listBlocks I fs s j).out = (blockList I fs s).map (inBlock I) := by
  simp only [listBlocks,charged,walk_out,select_out]
  rfl

def blockRate (n j : Nat) := setupWork n n+counted n (spanWork n j)+4

theorem list_blocks_le (w : ForestSize I b fs n) (s : State V) (j : Nat) :
    let a := listBlocks I fs s j
    a.work ≤ blockRate n j ∧ a.out.length ≤ n ∧ ∀ xs ∈ a.out, xs.length ≤ n := by
  have h : (blockList I fs s).length ≤ n := by rw [blockList_size]; exact w.blocks
  refine ⟨?_,?_,?_⟩
  · unfold blockRate listBlocks
    refine Nat.add_le_add_right (Nat.add_le_add (init_le w.vertices w.frames) ?_) _
    refine (mapped h (fun p _ => ?_)).work
    exact select_work w.vertices (fun _ => Nat.le_refl j)
  · rw [list_blocks_eq,List.length_map]; exact h
  · rw [list_blocks_eq]
    intro xs mem
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.le_trans (List.length_filter_le ..) w.vertices

theorem block_setup_poly {f : Nat → Nat} (p : Poly f) :
    Poly fun N => setupWork (f N) (f N) :=
  let y := p.plus (constant 1)
  (((constant 18).times y).times y).plus (constant 8)

theorem blocks_rate_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => blockRate (f N) (g N) :=
  ((block_setup_poly p).plus (counted_poly p (span_poly p q))).plus (constant 4)

def allBlocks (I : Instance V) (fs : List (Frame V)) (s : State V) (j : Nat)
    (f : List V → Result (List F)) :=
  let a := listBlocks I fs s j
  charged a.work (collect f a.out)

theorem all_blocks_eq (I : Instance V) (fs : List (Frame V)) (s : State V) (j : Nat)
    (f : List V → Result (List F)) : (allBlocks I fs s j f).out =
      (blockList I fs s).flatMap (fun p => (f (inBlock I p)).out) := by
  simp only [allBlocks,charged,collect_out,list_blocks_eq,List.flatMap_map]

def allBlocksRate (n j k : Nat) := blockRate n j+repeated n k+4

theorem all_blocks_le {f : List V → Result (List F)} (w : ForestSize I b fs n)
    (s : State V) (j : Nat) (h : ∀ xs, xs.length ≤ n → Fits (f xs) k) :
    Fits (allBlocks I fs s j f) (allBlocksRate n j k) := by
  have a := list_blocks_le w s j
  exact charge_le a.1 (fits_collect a.2.1 fun xs m => h xs (a.2.2 xs m))

theorem all_blocks_poly {f g u : Nat → Nat} (p : Poly f) (q : Poly g) (r : Poly u) :
    Poly fun N => allBlocksRate (f N) (g N) (u N) :=
  ((blocks_rate_poly p q).plus (repeated_poly p r)).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
