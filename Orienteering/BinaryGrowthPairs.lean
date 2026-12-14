import Orienteering.BinaryRequestPrices

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y hi limit η : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool}
    {xs ys : List Rat} {rs ss : List Fraction}
variable {J : InputJob} {P : Param.Job} {js : List InputJob} {ps : List Param.Job}
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {entries : List (Evaluation.Request V)}
    {π : Fraction × Fraction} {θ : Rat × Rat}

def allPairs (k : Nat) (js : List InputJob) (p q : Fraction) (m : Nat)
    (T : Tables V) (flags : List V) :=
  let a := pricePairs k js p q m
  let d := visit (both T k (gridWidth k) flags) a.out
  (⟨d.out,a.work+d.work+6⟩ : Eval _)

def allPairsCost (k : Nat) :=
  pairsCost k+visitCost (Param.gridCount k) (bothCost k (gridWidth k))+6

/-- The two records for a given entry are the ones used together by
Evaluation.makeMenu. The left record is shared by both parts of that menu. -/
theorem HasJobs.all_pairs
    (h : HasJobs k js (entries.map fun u => u.asQuery.task)) (v : Holds k p limit)
    (s : Holds k q η) (l : m ≤ k) (e : entries.length ≤ k)
    (d : Data k T I B) (a : Flags k flags A) :
    let z := allPairs k js p q m T flags
    Paired (MatchesBoth I A k (gridWidth k)) z.out (Evaluation.pricePairs entries limit η m).out ∧
    z.work ≤ allPairsCost k := by
  obtain ⟨g,c,u⟩ := h.request_pairs v s l e
  obtain ⟨r,b⟩ := visit_spec (g := id) (f := both T k (gridWidth k) flags)
    (Q := MatchesBoth I A k (gridWidth k)) g (fun _ _ x => both_spec d a x) u
  rw [List.map_id] at r
  exact ⟨r,Nat.add_le_add_right (Nat.add_le_add c b) 6⟩

open Poly
theorem all_pairs_poly : Poly allPairsCost := by
  have p := produce_poly Poly.input (grid_width_poly Poly.input)
  have d := visit_poly Param.grid_poly ((p.plus p).plus (constant 6))
  exact (pairs_poly.plus d).plus (constant 6)

end Forest

end Orienteering.Binary
