import Orienteering.SeriesPay

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}

open Discount
variable {ms ns : Moves V} {a h w' : V} {e : V × V} {D₀ D₁ κ : Rat}
  {z₀ : Zone V} {ts ps₀ : List (Trip V)} {j₀ : Group V} {old new : Pairs V}

variable {e₀ : Trip V} {α : Rat} {P : Pairs V → Prop}

variable {bs₀ cs : List (Discount.Block V)} {c₀ : Discount.Block V} {jobs : List (Group V)}
  {sol alt : Group V → List (Trip V)} {walks : Group V → Pairs V} {p₀ : Nat}

variable {amount : Group V → Rat} {other : List (Group V)} {rng : Group V → V}

variable {gs₀ : List (Gap.Slot V)} {x₀ y₀ : V} {devs links : Pairs V} {R₀ ρ : Rat}

variable {d₀ : Layout V} {g₀ : Gap.Slot V}

variable {cash : Rat}


/-- Only these argument lists are read to produce the paths and
the interpolation menu. No reference paths are passed to the code. -/
def runPaths (I : Instance V) (A : V → Bool) (lam limit : Rat) (n p₀ : Nat) (d : Layout V) :=
  d.edges (Batch.solveGroup I A lam limit n p₀)

def runChanges (I : Instance V) (A : V → Bool) (x : V) (l r limit : Rat) (n p₀ : Nat)
    (d : Layout V) :=
  d.changes (hubAt x) (Batch.solveGroup I A l limit n p₀) (Batch.solveGroup I A r limit n p₀)

def candidates (I : Instance V) (A : V → Bool) (b : Plan V) (l r η limit : Rat)
    (m n p₀ : Nat) (d : Layout V) :=
  menu I A b l r η m (runChanges I A b.x l r limit n p₀ d) (runPaths I A r limit n p₀ d)

structure Data (I : Instance V) (A : V → Bool) (b : Plan V) (l r η limit t κ α : Rat)
    (m n p₀ : Nat) (js : List Job) (anchors : List V) (d : Layout V)
    (β : Rat) (L R : Gap.Slot V → Rat) (walks : Group V → Pairs V) : Prop where
  grid : Mix.Grid I A b.x l r η limit m js
  pos : 0 ≤ t
  pp : 0 < p₀
  nonneg : 0 ≤ κ
  ready : Prepared I A b (sample I A l t) d β L R
  sep : Batch.Disjoint d.groups
  skip : ∀ j ∈ d.groups, ∀ v ∈ anchors, ¬ j.zone.vet v
  fits : Fits I A anchors b.a d
  loc : ∀ j ∈ d.groups, Local I A anchors κ α j
  comp : Batch.applies d.groups walks n

variable (c : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)

abbrev pricesAt (I : Instance V) (A : V → Bool) (l r η : Rat) (p₀ : Nat)
    (walks : Group V → Pairs V) :=
  quoteAt I (run I A l).periods (run I A r).periods p₀ η walks

include c in
theorem Data.construct :
    let fs := (run I A l).periods
    let amount := pricesAt I A l r η p₀ walks
    let H := runPaths I A l limit n p₀ d₀
    let H' := runPaths I A r limit n p₀ d₀
    let ms := runChanges I A b.x l r limit n p₀ d₀
    Placed I A anchors b.a fs amount 0 d₀ H ∧
    Placed I A anchors b.a fs amount 0 d₀ H' ∧
    Through (Both I A κ (Placed I A anchors b.a fs amount α d₀)) ms H H' := by
  let price := pricesAt I A l r η p₀ walks
  have ends (j) (m : j ∈ d₀.groups) :=
    under_both (walks := walks) (j₀ := j) c.grid c.pp (c.comp j m).1 (c.comp j m).2
  have h := (record I A c.grid.sides.1).1
  have low (j) (m : j ∈ d₀.groups) := (c.loc j m).finish (amount := price) (ends j m).1
  have high (j) (m : j ∈ d₀.groups) := (c.loc j m).finish (amount := price) (ends j m).2
  exact ⟨c.fits.endpoints h low,c.fits.endpoints h high,c.fits.steps h c.grid.fixed low high c.loc⟩

include c in
theorem Data.account (h : total (pricesAt I A l r η p₀ walks) d₀.groups ≤ cash) :
    Account I A b l r η limit t κ m js anchors d₀ β L R (pricesAt I A l r η p₀ walks) cash :=
  ⟨c.grid,c.nonneg,c.ready,c.sep,c.skip,h⟩


end Series

end Restricted

end Orienteering.Growth.Completion
