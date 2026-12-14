import Orienteering.BandAxisJointRules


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


def returned (I : Instance V) (b : Completion.Plan V) (f g : Growth.Record V)
    (j : Nat) (flags : List (V → Bool)) :=
  allBlocks I f.periods f.last j (fun xs => releaseAll I b g.periods g.last j xs flags)

theorem returned_eq (I : Instance V) (A : V → Bool) (b : Completion.Plan V) (l r : Rat)
    (j : Nat) :
    (returned I b (Growth.run I A l) (Growth.run I A r) j (jointRules I A l r)).out =
      Return.released I A b l r := by
  simp only [returned,all_blocks_eq,release_all_eq,Return.released]

def returnedRate (n j : Nat) := allBlocksRate n j (releaseRate n j)

theorem returned_le (a : ForestSize I b r₀.periods n) (d : ForestSize I b s₀.periods n)
    (num : s₀.periods.length+flags.length ≤ n) (j : Nat) :
    Fits (returned I b r₀ s₀ j flags) (returnedRate n j) :=
  all_blocks_le a _ j (fun _ hx => release_all_le d hx num _ j)

theorem returned_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => returnedRate (f N) (g N) :=
  all_blocks_poly p q (release_rate_poly p q)

def changeRows (I : Instance V) (b : Completion.Plan V) (f : Growth.Record V)
    (j : Nat) (ms : Moves V) :=
  collect (fun p : Pairs V × Pairs V =>
    offersFor I (reroute b p.1) f.periods f.last j p.2) ms

theorem change_rows_eq (I : Instance V) (A : V → Bool) (b : Completion.Plan V)
    (l : Rat) (j : Nat) (ms : Moves V) :
    (changeRows I b (Growth.run I A l) j ms).out = Series.offers I A b l ms := by
  simp only [changeRows,collect_out,offers_for_eq,Series.offers]

def changeRowsRate (m n j : Nat) := repeated m (allBlocksRate n j (changeRate n j))

theorem change_rows_le (a : ForestSize I b r₀.periods n)
    (len : k+r₀.periods.length ≤ n) (moves : Payload.Bounded ms k) (num : ms.length ≤ m)
    (j : Nat) : Fits (changeRows I b r₀ j ms) (changeRowsRate m n j) := by
  refine fits_collect num (fun q mem => ?_)
  have h := moves q mem
  exact offers_for_le (a.rerouted (Nat.le_trans (Nat.add_le_add_right h.1 _) len))
    (Nat.le_trans (Nat.add_le_add_right h.2 _) len) _ j

theorem change_rows_poly {f g u : Nat → Nat} (p : Poly f) (q : Poly g) (r : Poly u) :
    Poly fun N => changeRowsRate (f N) (g N) (u N) :=
  repeated_poly p (all_blocks_poly q r (change_rate_poly q r))

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
