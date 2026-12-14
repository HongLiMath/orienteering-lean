import Orienteering.BinaryCoordinate

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


variable {i₀ : Fin m} {v₁ v₂ : Node V m}
    {xs ys : List V}
open Prune.Trim (gap)


def coordinateCost (k m : Nat) :=
  let w := coordinateBits k m
  readCost k+readCost k+(addCost (w+1)+2)+cost (w+1)+mulCost (w+1)+addCost (w+1)+
    2*unaryCost (m+1)+16

theorem Data.interpolate_work (h : Data k T I B) (x y z : V) (m i : Nat) :
    (Binary.interpolate T k m i x y z).work ≤ coordinateCost k m := by
  have a := Nat.add_le_add (h.dist_work x z) (h.dist_work y z)
  simp only [Binary.interpolate,coordinateCost]
  refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add a (rsub_work ..)) ?_) (rmul_work ..)) (radd_work ..)) _) _
  exact Op.work .div _ _ _

theorem Data.coordinate_work (h : Data k T I B) (v : Node V m) (z : V) :
    (coordinate T k v z).work ≤ coordinateCost k m := by
  rcases v with x|⟨x,y,i⟩
  · refine Nat.le_trans (h.dist_work x z) ?_
    simp only [coordinateCost]
    omega
  · exact h.interpolate_work x y z _ _

def difference (w : Nat) (p q : Fraction) :=
  let u := atMost (w+1) p q
  let z := if u.out then rsub (w+w+1+1) q p else rsub (w+w+1+1) p q
  (⟨z.out,u.work+z.work+4⟩ : Eval _)

theorem difference_holds (h : Holds w p x) (g : Holds w q y) :
    Holds (w+w+1) (difference w p q).out (gap x y) := by
  simp only [difference,h.le g,gap]
  split
  · exact g.sub h (Nat.le_refl _)
  · exact h.sub g (Nat.le_refl _)

def differenceCost (w : Nat) := (lessCost (w+1)+2)+(addCost (w+w+1+1)+2)+4

theorem difference_work (w : Nat) (p q : Fraction) :
    (difference w p q).work ≤ differenceCost w := by
  simp only [difference,differenceCost,atMost,less_work]
  split <;> exact Nat.add_le_add_right (Nat.add_le_add_left (rsub_work ..) _) _

end Orienteering.Binary
