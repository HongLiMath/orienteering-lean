import Orienteering.SeriesOverall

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


open Poly

/-- The two numbers of rings may be arbitrary constants.
The layout sizes and number of time samples may grow polynomially. -/
theorem combined_poly {Q J T M : Nat → Nat} (hq : Poly Q) (hj : Poly J) (ht : Poly T)
    (hm : Poly M) (small large : Nat) :
    Poly fun N => combinedBound N (Q N) (J N) (T N) (M N) small large := by
  have blocks : Poly blockBound := (((constant 3).times input).plus (constant 1)).times input
  have expansion : Poly expansionBound := blocks.times (blocks.times input)
  have tables {f : Nat → Nat} (h : Poly f) :
      Poly (fun N => tableBound N (f N) (M N)) := by
    have k := hm.times ((h.plus ((constant 6).times input)).times input)
    exact ((expansion.plus (blocks.times k)).plus expansion).plus expansion
  have caps : Poly cap := blocks.times (input.plus (input.times ((constant 2).times input)))
  have edges (k : Nat) : Poly (fun N => ringEdges N k) :=
    (constant k).times (((constant 2).times input).plus (constant 4))
  have left := (Reserve.fixed_power small).plus (constant 1)
  have right := (Reserve.fixed_power large).plus (Reserve.fixed_power large)
  have ordinary := left.times blocks
  have H := (hq.times input).plus ht
  have moves := (((constant 2).times (hq.times input)).plus ((constant 2).times hq)).plus hj
  have flow := (moves.times caps).plus (tables H)
  have scale := (constant 2).plus ((constant (2^large)).times
    (((edges large).plus (constant large)).plus (constant 1)))
  have extra := (edges small).plus (constant small)
  have many := (((extra.plus moves).plus extra).times scale).times caps
  have switches := many.plus (tables (H.plus (edges small)))
  exact ((ordinary.plus ordinary).plus flow).plus (left.times (left.times (right.times switches)))

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
