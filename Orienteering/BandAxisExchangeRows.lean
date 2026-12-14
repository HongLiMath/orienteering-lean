import Orienteering.BandAxisMixRows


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


def exchanged (I : Instance V) (b : Completion.Plan V) (f : Wood V)
    (levels flags : List (V → Bool)) (j : Nat) (xs : List V) (x y : V) :=
  let a := treePass I (Wood.augment f x y) levels flags j xs
  let c := rotationChoice I f levels flags j a.out.1 x y
  let u := mixedRows I b c.out.1 j a.out.1 c.out.2
  charged (a.work+c.work+5) (firstRows I.vertices.length u)

theorem exchanged_eq (I : Instance V) (b : Completion.Plan V) (f : Wood V)
    (levels flags : List (V → Bool)) (j : Nat) (xs : List V) (x y : V) :
    (exchanged I b f levels flags j xs x y).out =
      let g := Wood.exchangePlan I f levels flags xs x y
      (Mix.entries I b g.1 (Wood.augmentedSet f flags xs x y) g.2).take I.vertices.length := by
  simp only [exchanged,charged,firstRows,mixed_rows_eq,rotation_choice_eq,tree_pass_eq,
    Wood.exchangePlan,Wood.augmentedSet]

def exchangeRate (n j : Nat) :=
  treePassRate n j+rotationCost n j+5+(mixedRowsCost n j+4*(n+1))+4

theorem exchanged_le (a : Sizes I f₀ levels flags n) (cb : PlanSize b n)
    (hx : xs.length ≤ n) (spare : f₀.links.length+1 ≤ n) (j : Nat) (x y : V) :
    Fits (exchanged I b f₀ levels flags j xs x y) (exchangeRate n j) := by
  have d : Sizes I (Wood.augment f₀ x y) levels flags n :=
    ⟨a.vertices,spare,a.blocks,a.rules⟩
  have u := tree_pass_le d hx j
  have v := rotation_choice_le a u.1 spare j x y
  exact charge_le (Nat.add_le_add_right (Nat.add_le_add u.2.2 v.2.2) 5)
    (first_rows_le a.vertices (mixed_rows_le a.vertices cb v.1 u.1 v.2.1 j))

theorem exchange_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly fun N => exchangeRate (f N) (g N) :=
  let a := ((tree_pass_poly p q).plus (rotation_poly p q)).plus (constant 5)
  (a.plus ((mixed_rows_poly p q).plus ((constant 4).times (p.plus (constant 1))))).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
