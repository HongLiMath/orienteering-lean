import Orienteering.BinaryCoordinateCost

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


def highest (w : Nat) (f : X → Eval Fraction) : List X → Eval Fraction
  | [] => ⟨zero,1⟩
  | x::xs =>
    let u := f x
    let z := highest w f xs
    let b := atMost (w+1) u.out z.out
    ⟨if b.out then z.out else u.out,u.work+z.work+b.work+6⟩

theorem highest_holds (h : ∀ x, Holds w (f x).out (g x)) (ls : List X) :
    Holds w (highest w f ls).out (Growth.peak g ls) := by
  induction ls with
  | nil => exact Holds.zero _
  | cons x xs ih =>
    simp only [highest,Growth.peak,(h x).le ih]
    split
    · exact ih
    · exact h x

def highestCost (w n m : Nat) := n*(m+lessCost (w+1)+8)+1

theorem highest_work {ls : List X} (w : Nat) (h : ∀ x, (f x).work ≤ m) (l : ls.length ≤ n) :
    (highest w f ls).work ≤ highestCost w n m := by
  have p : (highest w f ls).work ≤ highestCost w ls.length m := by
    clear l
    induction ls with
    | nil => simp [highest,highestCost]
    | cons x xs ih =>
      have u := h x
      simp only [highest,highestCost,atMost,less_work,List.length_cons,Nat.succ_mul xs.length]
      unfold highestCost at ih
      omega
  exact Nat.le_trans p (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) _)

def apart (T : Tables V) (k : Nat) (p q : Node V m) (v : V) :=
  let x := coordinate T k p v
  let y := coordinate T k q v
  let a := difference (coordinateBits k m) x.out y.out
  (⟨a.out,x.work+y.work+a.work+6⟩ : Eval _)

def apartCost (k m : Nat) :=
  coordinateCost k m + coordinateCost k m + differenceCost (coordinateBits k m) + 6

theorem Data.apart_holds (h : Data k T I B) (p q : Node V m) (v : V) :
    Holds (subdivisionBits k m) (apart T k p q v).out
      (gap (coordOf I p v) (coordOf I q v)) := by
  simp only [apart,subdivisionBits]
  exact difference_holds (h.coordinate_holds p v) (h.coordinate_holds q v)

theorem Data.apart_work (h : Data k T I B) (p q : Node V m) (v : V) :
    (apart T k p q v).work ≤ apartCost k m :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (h.coordinate_work p v)
    (h.coordinate_work q v)) (difference_work ..)) _

end Orienteering.Binary
