import Orienteering.SeriesPrecision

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

namespace Loops
open Classical
variable {K U₀ : Pairs V} {φ : Pairs V → Rat} {limit₀ excess₀ : Rat} {z₁ : Trip V} {rings : List (Trip V)}

variable {oldLoops newLoops : List (Trip V)} {leftZone rightZone : Region V}
    {oldCost newCost : Rat}
variable (c : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)

open Discount.Reserve
variable {cfg : Scheme V} {ceiling : Rat} {points : List V} {radius rad : Rat}
  {p' : V → Bool} {res : Rat}

variable {cash goal leftCash rightCash leftGoal rightGoal : Rat}

variable {v₀ v₁ : Choice V}

variable {grid₀ : List Rat} {endPrice : Rat} {col : Column V} {cols : List (Column V)}
  {lines : List (DP.Arc V)} {pick : Rat → DP.Arc V} {quota : Rat}

open Program
variable {q₀ ref fee R' : Rat} {a₀ a₁ : DP.Arc V} {N₀ : Network V} {i₀ i₁ i₂ : Nat}
  {proofs : List (Line V)} {ds₀ : List (DP.Arc V)}

variable {book : Book V} {b₀ : V} {save save' ref' fee' quota' : Rat} {o : List V}

open Strip (starts ends along_join)

variable {loS hiS : Strip.State V} {ports : List (Port V)} {extras : List (Proposal V)} {queries : List (Query V)}

variable {args : Draft V}

variable {g : Rat}

namespace Accuracy


open Poly

theorem scale_poly : Poly scale := by
  have e : Poly price := ((constant 3).times input).times input
  have c : Poly debit := (input.plus (constant 1)).plus ((constant 4).times e)
  have t : Poly timed := ((constant 6).times e).plus input
  have k : Poly width := ((((constant 0).times input).plus (constant 0)).plus
    ((constant 1).times (((constant 2).times input).plus (constant 4)))).plus
    ((constant 6).times input) |>.plus (constant 1)
  have a : Poly (fun N => early N (width N)) :=
    (((constant 4).times (k.plus (constant 2))).times ((constant 2).times e)).plus
    (((constant 2).times (k.plus (constant 6))).times t)
  have base := (constant 4).times (input.times c)
  have o : Poly ordinary := (constant 2).plus base
  have sw : Poly (fun N => adjust N (width N)) :=
    (base.plus ((constant 2).times a)).plus
      ((((constant 2).times k).plus (constant 4)).times ((constant 2).times e))
  have z : Poly endCost := (base.plus ((constant 4).times ((constant 2).times e))).plus
    ((constant 8).times e)
  have all : Poly switch := ((((constant 32).times e).plus (constant 6)).plus sw).plus z
  exact (o.plus all).plus (constant 1)

theorem times_poly : Poly times := by
  have size := input.plus (constant 1)
  have d : Poly denominator := ((constant 128).times size).times scale_poly
  exact ((constant 12).times size).times d

theorem rounds_poly : Poly rounds :=
  (((constant 2).times input).plus (constant 1)).times times_poly

end Accuracy


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
