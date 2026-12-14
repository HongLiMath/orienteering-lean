import Orienteering.BandAxisDiscountBlocks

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


def zoneRun (I : Instance V) (A : V → Bool) (l D : Rat) (Z : Zone V) (qs : Pairs V)
    (n k p j : Nat) :=
  let r := Meter.evaluate I A l
  let z := readBlocks I Z qs r.out.periods j
  let L := Zone.limit qs.length n p D z.out
  let f : Wood V := ⟨r.out.last.rep,Growth.edges r.out⟩
  let N := I.vertices.length
  let a := paired I f (Zone.charged I Z L) z.out qs n k p (blockVisit N j) (frameRoom N)
  (⟨a.out,r.work+z.work+a.work+16*(z.out.length+r.out.periods.length+qs.length+1)⟩ : Result _)

theorem zone_eq (I : Instance V) (A : V → Bool) (l D : Rat) (Z : Zone V) (qs : Pairs V)
    (n k p j : Nat) :
    (zoneRun I A l D Z qs n k p j).out = Zone.route I A l D Z qs n p := by
  simp only [zoneRun,paired_eq,readBlocks_eq,Meter.evaluate_eq,Zone.route,completeTree]

def zoneWork (N n k p j : Nat) :=
  Meter.limit N+blocksCost N k j+pairedWork n k p (blockVisit N j) (frameRoom N)+
    16*(frameRoom N+3*N+k+1)

theorem zone_le (A : V → Bool) (pos : 0 ≤ l) (D : Rat) (Z : Zone V)
    (hi : I.vertices.length ≤ n) (len : qs.length ≤ k) (p j : Nat) :
    (zoneRun I A l D Z qs n k p j).work ≤ zoneWork I.vertices.length n k p j := by
  obtain ⟨work,size⟩ := readBlocks_le I A pos Z len j
  have rows := Growth.length_bound I A pos
  have tree : (completeTree I A l).links.length ≤ 3*n :=
    Nat.le_trans (List.length_filterMap_le ..) (Nat.le_trans rows (Nat.mul_le_mul_left _ hi))
  simp only [zoneRun,Meter.evaluate_eq]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Meter.evaluate_bound I A pos) work) ?_)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add size rows) len) 1))
  exact paired_le hi tree len size _ _ _

end Evaluation

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
