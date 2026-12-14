import Orienteering.RecoveryFollow

namespace Orienteering.Discount.Recovery.Rounding
open DP Growth Growth.Meter Poly Growth.Param Wood Wood.Measure
variable {V : Type} [DecidableEq V] {I : Instance V} {x y : V} {es ds qs : List (V × V)}
  {f : Wood V} {n m k h j : Nat} {top : List (Discount.Block V)}

/-- Both endpoint scans and the copy made when appending a bridge
are charged on the current arc list, including earlier bridges. -/
def scanCost (u j : Nat) := u*(2*j+24)+20

def expandBlocks (j : Nat) (I : Instance V) (f : Wood V) (es : List (V × V)) :
    List (Discount.Block V) → Result (List (V × V))
  | [] => ⟨es,1⟩
  | b::bs =>
    let k := scanCost es.length j
    match Discount.visits b false es, Discount.visits b true es with
    | [x], [y] =>
      let a := followTree I f x y I.vertices.length
      let t := expandBlocks j I f (es ++ a.out) bs
      ⟨t.out,k+a.work+t.work⟩
    | _,_ => ⟨es,k+1⟩

theorem expand_eq (j : Nat) (I : Instance V) (f : Wood V) (es : List (V × V))
    (top : List (Discount.Block V)) :
    (expandBlocks j I f es top).out = reopen I f es top := by
  induction top generalizing es with
  | nil => rfl
  | cons b bs ih =>
    rw [expandBlocks,reopen]
    simp only [follow_eq,ih,joinPath]
    split <;> simp_all

theorem expand_le (a : I.vertices.length ≤ n) (b : f.links.length ≤ n)
    (room : es.length + top.length*n ≤ m) (j : Nat) :
    (expandBlocks j I f es top).work ≤ top.length*(scanCost m j + bridgeCost n)+1 := by
  induction top generalizing es with
  | nil => simp [expandBlocks]
  | cons c cs ih =>
    rw [List.length_cons,Nat.succ_mul cs.length n] at room
    have h : es.length ≤ m := by omega
    have cost : scanCost es.length j ≤ scanCost m j :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _
    rw [expandBlocks,List.length_cons,Nat.succ_mul cs.length (scanCost m j + bridgeCost n)]
    simp only
    split
    · rename_i x y _ _
      obtain ⟨len,le⟩ := follow_le a b x y I.vertices.length
      have p : (followTree I f x y I.vertices.length).work ≤ bridgeCost n :=
        Nat.le_trans le (Nat.add_le_add_right (Nat.mul_le_mul_right _ a) 1)
      specialize ih (es:=es ++ (followTree I f x y I.vertices.length).out)
        (by rw [List.length_append]; omega)
      dsimp only
      omega
    · dsimp only; omega

end Orienteering.Discount.Recovery.Rounding
