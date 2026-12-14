import Orienteering.BandSearchTriples

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary.Generate Meter Poly
variable {X Y Z T : Type} {i j k : Nat}

def generateParts (I : Instance V) (M : Nat) : Meter.Result (List (Part V)) :=
  let edges := productRows Prod.mk I.vertices I.vertices
  let pairs := enumerate edges.out M
  let starts := enumerate I.vertices M
  let plans := triples Carve.Plan.mk starts.out pairs.out pairs.out
  let windows := triples Part.win I.vertices plans.out pairs.out
  let rows := prepend Part.gap windows.out edges.out
  ⟨rows.out,edges.work+pairs.work+starts.work+plans.work+windows.work+rows.work+10⟩

def partsCost (M N : Nat) :=
  let Q := listBound (N*N) M
  N*(N*4+4)+1 + wordCost (N*N) M + wordCost N M +
    tripleCost (listBound N M) Q Q + tripleCost N (Carve.countBound M N) Q + (N*N*4+1)+10

omit [DecidableEq V] in
theorem generateParts_eq (I : Instance V) (M : Nat) :
    (generateParts I M).out = parts I M ∧
    (generateParts I M).work ≤ partsCost M I.vertices.length := by
  let vertices := I.vertices
  let edges := pairsOf vertices vertices
  have eq : (productRows Prod.mk vertices vertices).out = edges := (product_eq ..).1
  have ps := enumerate_eq edges M
  have ss := enumerate_eq vertices M
  have plans : (triples Carve.Plan.mk (words vertices M) (words edges M) (words edges M)).out =
      Carve.proposals I M := (triples_eq ..).1
  change (generateParts I M).out = parts I M ∧ _
  unfold edges vertices at *
  simp only [generateParts,eq,ps.1,ss.1,plans,(prepend_eq ..).1,(prepend_eq ..).2,
    parts,(product_eq ..).2,pairs_size]
  constructor
  · rw [(triples_eq ..).1]
  have p := words_size (pairsOf I.vertices I.vertices) M
  rw [pairs_size] at p
  rw [pairs_size] at ps
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) ps.2) ss.2)
    (triple_le Carve.Plan.mk (words_size I.vertices M) p p))
    (triple_le Part.win (Nat.le_refl _) (Carve.proposal_count I M) p))
    (Nat.le_refl _)) (Nat.le_refl _)

theorem partsCost_poly (M : Nat) : Poly (partsCost M) := by
  have pairs := input.times input
  have p := list_poly pairs M
  have e := (input.times ((input.times (constant 4)).plus (constant 4))).plus (constant 1)
  have q := (pairs.times (constant 4)).plus (constant 1)
  exact (((((e.plus (word_poly pairs M)).plus (word_poly input M)).plus
    (triple_poly (list_poly input M) p p)).plus (triple_poly input (Carve.count_poly M) p)).plus
    q).plus (constant 10)

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
