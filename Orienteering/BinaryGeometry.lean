import Orienteering.BinaryMatrix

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

variable {X : Type} {f : X → Eval Fraction} {g : X → Rat}


def refinedDist (T : Tables V) (k : Nat) (p q : Node V m) :=
  highest (subdivisionBits k m) (apart T k p q) T.vertices

def refinedDistCost (k m : Nat) := highestCost (subdivisionBits k m) k (apartCost k m)

theorem Data.refined_dist (h : Data k T I B) (p q : Node V m) :
    Represents (refinedDist T k p q).out ((subdivide I m).d p q) ∧
    (refinedDist T k p q).work ≤ refinedDistCost k m := by
  simp only [refinedDist,h.vertices]
  exact ⟨(highest_holds (h.apart_holds p q) I.vertices).rep,
    highest_work _ (h.apart_work p q) h.size⟩

def refinedPrize (T : Tables V) (k : Nat) : Node V m → Eval Fraction
  | .inl x => lookup k x T.prize
  | .inr _ => ⟨zero,1⟩

theorem Data.refined_prize (h : Data k T I B) (p : Node V m) :
    Represents (refinedPrize T k p).out ((subdivide I m).w p) ∧
    (refinedPrize T k p).work ≤ readCost k := by
  rcases p with x | i
  · exact ⟨h.prize x,Nat.le_trans (lookup_work ..) (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.le_trans h.prize_len (Nat.le_add_left ..))) _)⟩
  · exact ⟨zero_rep,by simp [refinedPrize,readCost]⟩

def nodes (vs : List V) (m : Nat) : List (Node V m) :=
  vs.map Sum.inl ++ (pairsOf vs (pairsOf vs (List.finRange m))).map Sum.inr

def nodeCost (m N : Nat) := 32*((m+1)*(m+1)+orderSub m N+N*m+1)

def subdivideData (T : Tables V) (k m : Nat) :=
  let vs := nodes T.vertices m
  let d := matrix vs (refinedDist T k) (refinedPrize T k)
  (⟨d.out,d.work+nodeCost m T.vertices.length+6⟩ : Eval _)

def subdivisionCost (m N k : Nat) :=
  matrixCost (orderSub m N) (refinedDistCost k m) (readCost k)+nodeCost m N+6

theorem Data.subdivide_data (h : Data k T I B) (m : Nat) :
    Data (subWidth m I.vertices.length k) (subdivideData T k m).out (subdivide I m) 0 ∧
    (subdivideData T k m).work ≤ subdivisionCost m I.vertices.length k := by
  have e : (subdivide I m).vertices.length = orderSub m I.vertices.length := all_length ..
  have l := Nat.le_trans (Nat.le_of_eq e)
    (Nat.le_add_right _ (subdivisionBits k m))
  have d := matrix_data (I := subdivide I m) l
    ((h.raw.subdivision m).mono (Nat.le_add_left ..))
    (fun p q => (h.refined_dist p q).1) (fun p => (h.refined_prize p).1)
  have w := matrix_work (subdivide I m).vertices
    (fun p q => (h.refined_dist p q).2) (fun p => (h.refined_prize p).2)
  rw [e] at w
  simp only [subdivideData,h.vertices]
  exact ⟨d,Nat.add_le_add_right (Nat.add_le_add_right w _) _⟩

end Orienteering.Binary
