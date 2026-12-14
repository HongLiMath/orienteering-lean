import Orienteering.BandAxisCostedFlow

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


def paired (I : Instance V) (tree : Wood V) (d : V × V → Rat) (bs : List (Discount.Block V))
    (qs : Pairs V) (n k p j m : Nat) :=
  let t := integerArcs I tree d bs qs n k p j m
  let z := Recovery.Pairing.pair t.out qs
  (⟨z.out,t.work+z.work+4⟩ : Result _)

theorem paired_eq (I : Instance V) (tree : Wood V) (d : V × V → Rat) (bs : List (Discount.Block V))
    (qs : Pairs V) (n k p j m : Nat) :
    (paired I tree d bs qs n k p j m).out =
      pairPaths (Discount.flow I tree d bs qs n p) qs := by
  simp only [paired,Recovery.Pairing.pair_eq,integer_eq]

def pairedWork (n k p j m : Nat) :=
  let K := roundingRoom n k p m
  roundedWork n k p j m + Recovery.Pairing.cost (K+K*K) k + 4

theorem paired_le (hi : I.vertices.length ≤ n) (ht : tree.links.length ≤ 3*n)
    (len : qs.length ≤ k) (sz : blocks.length ≤ m) (d : V × V → Rat) (j p : Nat) :
    (paired I tree d blocks qs n k p j m).work ≤ pairedWork n k p j m := by
  obtain ⟨work,size⟩ := integer_spec hi ht len sz d j p
  exact Nat.add_le_add_right (Nat.add_le_add work (Recovery.Pairing.pair_le len size)) _

theorem paired_poly {f g u v w : Nat → Nat} (a : Poly f) (b : Poly g) (c : Poly u)
    (d : Poly v) (e : Poly w) :
    Poly fun N => pairedWork (f N) (g N) (u N) (v N) (w N) := by
  have cnt := response_poly a b c
  have K := (((constant 3).times a).plus ((constant 2).times (e.plus cnt))).plus (constant 1)
  have j := (d.plus (constant 8)).plus (e.times (((constant 2).times d).plus (constant 16)))
  have prev := ((fraction_poly d e b c a).plus ((constant 4).times cnt)).plus
    (Rounding.cost_poly K j)
  exact ((prev.plus (constant 24)).plus
    (Recovery.Pairing.cost_poly (K.plus (K.times K)) b)).plus (constant 4)

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
