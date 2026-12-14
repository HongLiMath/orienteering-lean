import Orienteering.BinaryJointPrices

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y hi limit η : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool}
    {xs ys : List Rat} {rs ss : List Fraction}

def place (k : Nat) (p : Fraction) : List Fraction → Eval (List Fraction)
  | [] => ⟨[p],3⟩
  | q::qs =>
    let u := atMost (k+1) p q
    if u.out then ⟨p::q::qs,u.work+6⟩ else
      let b := place k p qs
      ⟨q::b.out,b.work+u.work+6⟩

def placeCost (k n : Nat) := n*(lessCost (k+1)+8)+3

theorem place_spec (a : Holds k p x) (u : Paired (Holds k) rs xs) :
    Paired (Holds k) (place k p rs).out (Param.PriceGrid.place x xs).out ∧
    (place k p rs).work ≤ placeCost k xs.length := by
  induction u with
  | nil => exact ⟨.cons a .nil,by simp [place,placeCost]⟩
  | @cons y z ys zs d e ih =>
    obtain ⟨r,c⟩ := ih
    have fee : (atMost (k+1) p y).work = lessCost (k+1)+2 := by simp only [atMost,less_work]
    simp only [place,Param.PriceGrid.place,a.le d,fee,List.length_cons,placeCost,Nat.succ_mul zs.length]
    unfold placeCost at c
    split
    · exact ⟨.cons a (.cons d e),by simp only; omega⟩
    · exact ⟨.cons d r,by simp only; omega⟩

def sort (k : Nat) : List Fraction → Eval (List Fraction)
  | [] => ⟨[],2⟩
  | x::xs =>
    let a := sort k xs
    let u := place k x a.out
    ⟨u.out,a.work+u.work+4⟩

def sortCost (k n : Nat) := n*(placeCost k n+4)+2

theorem sort_spec (u : Paired (Holds k) rs xs) (l : xs.length ≤ n) :
    Paired (Holds k) (sort k rs).out (xs.mergeSort fun a b => decide (a ≤ b)) ∧
    (sort k rs).work ≤ sortCost k n := by
  rw [← Param.PriceGrid.sort_eq]
  suffices Paired (Holds k) (sort k rs).out (Param.PriceGrid.sort xs).out ∧
      (sort k rs).work ≤ xs.length*(placeCost k n+4)+2 from
    ⟨this.1,Nat.le_trans this.2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) 2)⟩
  induction u with
  | nil => exact ⟨.nil,by simp [sort]⟩
  | @cons p x ps xs d _ ih =>
    have b := Nat.le_of_succ_le l
    obtain ⟨v,c⟩ := ih b
    obtain ⟨r,m⟩ := place_spec d v
    have e := Nat.le_trans (Nat.le_of_eq (Param.PriceGrid.sort_perm xs).length_eq) b
    have w : (place k p (sort k ps).out).work ≤ placeCost k n :=
      Nat.le_trans m (Nat.add_le_add_right (Nat.mul_le_mul_right _ e) _)
    refine ⟨r,?_⟩
    simp only [sort,List.length_cons,Nat.succ_mul xs.length]
    omega

end Forest

end Orienteering.Binary
