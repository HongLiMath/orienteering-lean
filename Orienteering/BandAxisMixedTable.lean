import Orienteering.BandAxisMixTimes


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


structure TableSize (I : Instance V) (b : Completion.Plan V) (f g : Growth.Record V)
    (n : Nat) : Prop where
  left : ForestSize I b f.periods n
  right : ForestSize I b g.periods n
  room : b.H.length+f.periods.length+g.periods.length ≤ n
  start : f.periods.length+1 ≤ n
  stop : g.periods.length+1 ≤ n
  total : g.periods.length+(g.periods.length+1)*I.vertices.length ≤ n

def mixedTable (I : Instance V) (b : Completion.Plan V) (f g : Growth.Record V)
    (flags : List (V → Bool)) (j : Nat) (η : Rat) (m : Nat) :=
  let z := screen b.H j flags
  charged z.work (allBlocks I f.periods f.last j
    (fun xs => successive I b f g z.out j xs η m))

theorem mix_table_eq (I : Instance V) (A : V → Bool) (b : Completion.Plan V)
    (l r η : Rat) (j m : Nat) :
    (mixedTable I b (Growth.run I A l) (Growth.run I A r) (jointRules I A l r) j η m).out =
      Mix.table I A b l r η m := by
  have h : (screen b.H j (jointRules I A l r)).out = Mix.masks I A b.H l r := by
    rw [screen,select_out]; rfl
  simp only [mixedTable,charged,all_blocks_eq,h,successive_eq,Mix.table]

def mixTableRate (n j m : Nat) := maskWork n j+allBlocksRate n j (timeRate n j m)+4

theorem mix_table_le (sz : TableSize I b r₀ s₀ n) (num : flags.length ≤ n)
    (j : Nat) (η : Rat) (m : Nat) :
    Fits (mixedTable I b r₀ s₀ flags j η m) (mixTableRate n j m) := by
  have z := screen_le sz.left.plan.paths num j
  exact charge_le z.1 (all_blocks_le sz.left _ j
    (fun _ hx => successive_le sz.left.vertices sz.left.plan sz.room z.2 hx j η m))

theorem mix_table_poly {f g u : Nat → Nat} (p : Poly f) (q : Poly g) (r : Poly u) :
    Poly fun N => mixTableRate (f N) (g N) (u N) :=
  ((mask_work_poly p q).plus (all_blocks_poly p q (time_rate_poly p q r))).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
