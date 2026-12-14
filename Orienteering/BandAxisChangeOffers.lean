import Orienteering.BandAxisForestBlocks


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




def goChange (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (es : Pairs V) (xs : List V) :=
  let a := pass I b fs s j xs es none
  let z := goToward I b fs s j a.out.1
  let w := collect (goPhases I (reroute b es) fs s j a.out.1) I.vertices
  charged a.work (joinRows z w)

theorem go_change_eq (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (es : Pairs V) (xs : List V) :
    (goChange I b fs s j es xs).out = Restricted.change b es I fs s xs := by
  simp only [goChange,pass_eq,charged,joinRows,collect_out,phases_eq,toward_eq,
    Restricted.change,Restricted.peak]

def changeRate (n j : Nat) :=
  passCost n j+appendCost (towardRate n j) (repeated n (phasesRate n j))+4

theorem go_change_le (w : ForestSize I b fs n) (len : es.length+fs.length ≤ n)
    (hx : xs.length ≤ n) (s : State V) (j : Nat) :
    Fits (goChange I b fs s j es xs) (changeRate n j) := by
  have h : es.length ≤ n := Nat.le_trans (Nat.le_add_right ..) len
  have a := pass_le w hx h s j none
  exact charge_le a.2.2 (join_le (toward_le w a.1 s j)
    (fits_collect w.vertices (fun v _ => phases_le (w.rerouted len) a.1 s j v)))

def offersFor (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V)) (s : State V)
    (j : Nat) (es : Pairs V) :=
  allBlocks I fs s j (goChange I b fs s j es)

theorem offers_for_eq (I : Instance V) (b : Completion.Plan V) (fs : List (Frame V))
    (s : State V) (j : Nat) (es : Pairs V) :
    (offersFor I b fs s j es).out = candidatesFor I b es fs s := by
  simp only [offersFor,all_blocks_eq,go_change_eq,candidatesFor,inBlock]

theorem offers_for_le (w : ForestSize I b fs n) (len : es.length+fs.length ≤ n)
    (s : State V) (j : Nat) : Fits (offersFor I b fs s j es)
      (allBlocksRate n j (changeRate n j)) :=
  all_blocks_le w s j (fun _ hx => go_change_le w len hx s j)

theorem change_rate_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => changeRate (f N) (g N) :=
  let a := phases_poly p q
  ((pass_poly p q).plus (append_poly a.2 (repeated_poly p a.1))).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
