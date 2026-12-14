import Orienteering.BandVolume

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks Growth.Completion.Restricted.Series.Loops Transport
variable [DecidableEq V] {q E slots : Nat} {B W : Rat}
    {s : Scales slots (variationFactor q) E}
variable {bs : List (Row V)} {ps : List (List V)} {i j : V} {b : Row V}
open Refine Poly

theorem word_mono {l m : Nat} (h : l ≤ m) (k : Nat) :
    wordBudget l k ≤ wordBudget m k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [wordBudget,wordBudget]
    exact Nat.add_le_add (Nat.add_le_add_right ih 3)
      (Nat.mul_le_mul h (Nat.add_le_add_left (Nat.mul_le_mul_left 6 (listBound_mono h k)) 4))

def perTrial (k n : Nat) := 2 + (k+1)*(n+2)

/-- Count generation of pair lists, calls to the local walk library,
entries in the pool, generation of lists of rows, and the lengths of
all final walks. The cost inside each library call is still separate. -/
def material (s : Scales slots (variationFactor q) E) (I : Instance V)
    (a : V) (R : Rat) (k : Nat) :=
  let pool := rows s I a R (8*R) k
  generation I k + ((choices I k).length+1)*(pairsOf I.vertices I.vertices).length +
    Param.visits (fun b => 1 + (visits b).length) pool +
    wordWork pool k +
    Param.visits (fun w => 2 + w.length) (routes s I a R k)

def materialBound (s : Scales slots (variationFactor q) E) (k n : Nat) :=
  generationBound k n + (Refine.listBound (n*n) k+1)*(n*n) +
    rowCap s k n*(1+(n+2)) + wordBudget (rowCap s k n) k +
    routeBound s k n * perTrial k n

theorem material_poly (s : Scales slots (variationFactor q) E) (k : Nat) :
    Poly (materialBound s k) := by
  have sq := input.times input
  have words := Refine.list_poly sq k
  have pool : Poly (rowCap s k) := words.times (sq.times s.list_poly)
  have setup := (generation_poly k).plus ((words.plus (constant 1)).times sq)
  have fill := pool.times ((constant 1).plus (input.plus (constant 2)))
  have size : Poly (perTrial k) :=
    (constant 2).plus ((constant (k+1)).times (input.plus (constant 2)))
  exact ((setup.plus fill).plus (word_poly pool k)).plus ((routes_poly s k).times size)

theorem material_le (s : Scales slots (variationFactor q) E) (I : Instance V)
    (a : V) (R : Rat) (k : Nat) :
    material s I a R k ≤ materialBound s k I.vertices.length := by
  let pool := rows s I a R (8*R) k
  have cnt := row_count s I a R (8*R) k
  have choices_le : (choices I k).length ≤ Refine.listBound (I.vertices.length*I.vertices.length) k := by
    rw [choices,← pairs_size]; exact words_size ..
  have calls := Nat.mul_le_mul (Nat.add_le_add_right choices_le 1)
    (Nat.le_of_eq (pairs_size I.vertices I.vertices))
  have setup := Nat.add_le_add (generation_le I k) calls
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add setup ?_)
    (Nat.le_trans (word_le pool k) (word_mono cnt k))) ?_
  · refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ cnt)
    exact fun _ m => Nat.add_le_add_left (row_length m) 1
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (routes_le s I a R k))
  exact fun _ m => Nat.add_le_add_left (routes_size m) 2

end Orienteering.Discount.Carve.Band
