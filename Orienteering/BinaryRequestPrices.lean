import Orienteering.BinaryPriceNeighbors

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

theorem HasJobs.request_pairs
    (h : HasJobs k js (entries.map fun u => u.asQuery.task)) (v : Holds k p limit)
    (s : Holds k q η) (l : m ≤ k) (e : entries.length ≤ k) :
    let z := pricePairs k js p q m
    let ys := (Evaluation.pricePairs entries limit η m).out
    Paired (Two (gridWidth k)) z.out ys ∧ z.work ≤ pairsCost k ∧
    ys.length ≤ Param.gridCount k := by
  have len : (entries.map fun u => u.asQuery.task).length ≤ k := by simp [e]
  obtain ⟨a,b⟩ := h.pairs_spec v s l len
  simp only [Evaluation.pricePairs,Discount.Carve.Band.Boundary.Whole.Sweep.Metered.Fields.table_eq]
  exact ⟨a,b,Nat.le_trans (Param.neighbor_length _)
    (Param.grid_count (h.params l len) limit η)⟩

def both (T : Tables V) (k j : Nat) (flags : List V) (π : Fraction × Fraction) :=
  let a := produce T k j flags π.1
  let b := produce T k j flags π.2
  (⟨(a.out,b.out),a.work+b.work+6⟩ : Eval _)

def bothCost (k j : Nat) := produceCost k j+produceCost k j+6

def MatchesBoth (I : Instance V) (A : V → Bool) (k j : Nat)
    (z : Journal V × Journal V) (θ : Rat × Rat) :=
  let w := capacity k 0 j (3*k)
  DescribesRun I w z.1 (Meter.evaluate I A θ.1).out ∧
  DescribesRun I w z.2 (Meter.evaluate I A θ.2).out

theorem both_spec (h : Data k T I B) (d : Flags k flags A) (u : Two j π θ) :
    MatchesBoth I A k j (both T k j flags π).out θ ∧
    (both T k j flags π).work ≤ bothCost k j := by
  obtain ⟨a,v⟩ := produce_spec h d u.1
  obtain ⟨b,c⟩ := produce_spec h d u.2
  simp only [MatchesBoth,Meter.evaluate_eq,both]
  exact ⟨⟨a,b⟩,Nat.add_le_add_right (Nat.add_le_add v c) _⟩

end Forest

end Orienteering.Binary
