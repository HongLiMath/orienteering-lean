import Orienteering.BandAxisMixedTable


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


def returnRows (I : Instance V) (b : Completion.Plan V) (f g : Growth.Record V)
    (j : Nat) (η : Rat) (m : Nat) :=
  let w := matchingRules I f g j
  let a := expandBlocksAt I b f.periods f.last j
  let c := mixedTable I b f g w.out j η m
  let d := returned I b f g j w.out
  let e := expandBlocksAt I b g.periods g.last j
  charged w.work (joinRows (joinRows (joinRows a c) d) e)

theorem return_rows_eq (I : Instance V) (A : V → Bool) (b : Completion.Plan V)
    (l r η : Rat) (j m : Nat) :
    (returnRows I b (Growth.run I A l) (Growth.run I A r) j η m).out =
      Return.table I A b l r η m := by
  have u : (matchingRules I (Growth.run I A l) (Growth.run I A r) j).out =
      jointRules I A l r := joint_eq ..
  simp only [returnRows,charged,joinRows,u,expansions_eq,mix_table_eq,returned_eq,Return.table]

def returnRate (n j m : Nat) :=
  let a := expansionRate n j
  jointRate n j+appendCost (appendCost (appendCost a (mixTableRate n j m)) (returnedRate n j)) a+4

theorem return_rows_le (sz : TableSize I b r₀ s₀ n) (j : Nat) (η : Rat) (m : Nat) :
    Fits (returnRows I b r₀ s₀ j η m) (returnRate n j m) := by
  have w := joint_le sz.left sz.right j
  have total := Nat.le_trans (Nat.add_le_add_left w.2 _) sz.total
  have a := expansions_le sz.left sz.start r₀.last j
  have c := mix_table_le sz (Nat.le_trans w.2 sz.right.blocks) j η m
  have d := returned_le sz.left sz.right total j
  have e := expansions_le sz.right sz.stop s₀.last j
  exact charge_le w.1 (join_le (join_le (join_le a c) d) e)

theorem return_rate_poly {f g u : Nat → Nat} (p : Poly f) (q : Poly g) (r : Poly u) :
    Poly fun N => returnRate (f N) (g N) (u N) :=
  let a := expansion_poly p q
  let b := append_poly a (mix_table_poly p q r)
  let d := append_poly (append_poly b (returned_poly p q)) a
  ((joint_rate_poly p q).plus d).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
