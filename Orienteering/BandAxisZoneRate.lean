import Orienteering.BandAxisZoneSolver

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
    {rows : List (DP.Entry V)} {arcs : List (DP.Arc V)} {h₀ R : Rat}

open Discount.Recovery
variable {blocks : List (Discount.Block V)} {z₀ : Zone V} {tree : Wood V} {fee₀ : V × V → Rat}
    {N₀ K₀ P₀ : Nat} {j₀ : Group V}


theorem zone_poly {f g u v : Nat → Nat} (a : Poly f) (b : Poly g)
    (c : Poly u) (d : Poly v) :
    Poly fun N => zoneWork N (f N) (g N) (u N) (v N) := by
  have stages := (constant 3).times input
  have bs := stages.times input
  have read := ((((constant 16).times Poly.succ).plus ((constant 2).times d)).plus (constant 64))
  have cells := (b.plus (Poly.succ.times Poly.succ)).plus (constant 1)
  have select := cells.times (((constant 4).times read).plus (constant 16))
  have fixed := ((constant 32).times ((stages.plus bs).plus (constant 1))).times Poly.succ
  have load := (repeated_poly bs select).plus fixed
  exact ((Meter.limit_poly.plus load).plus (paired_poly a b c read bs)).plus
    ((constant 16).times (((bs.plus stages).plus b).plus (constant 1)))

def priceGroup (I : Instance V) (A : V → Bool) (l D : Rat) (n k p j : Nat) (u : Group V) :=
  zoneRun I A l D u.zone u.qs n k p j

theorem priceGroup_eq (I : Instance V) (A : V → Bool) (l D : Rat) (n k p j : Nat)
    (u : Group V) :
    (priceGroup I A l D n k p j u).out = Batch.solveGroup I A l D n p u :=
  zone_eq ..

theorem priceGroup_le (A : V → Bool) (pos : 0 ≤ l) (D : Rat)
    (hi : I.vertices.length ≤ n) (len : j₀.qs.length ≤ k) (p j : Nat) :
    (priceGroup I A l D n k p j j₀).work ≤ zoneWork I.vertices.length n k p j :=
  zone_le A pos D _ hi len p j

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
