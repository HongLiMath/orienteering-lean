import Orienteering.BinaryRead

namespace Orienteering.Binary

open Bits
variable {V X : Type} {I : Instance V} {N H k n b j : Nat} {B : Rat}
  {a s t : V} {xs ys : List V} {ps : List (List V)}

variable [DecidableEq V] {T : Tables V}


def width (k : Nat) := (k+1)*(k+1)+k

theorem width_ge (k : Nat) : k ≤ width k := Nat.le_add_left .. 

def readCost (k : Nat) := (k*k+k)*(4*(k+1))+2
def travelStep (k : Nat) := readCost k + addCost (width k+1) + 8

def travel (T : Tables V) (k : Nat) (s t : V) : List V → Eval Fraction
  | [] => lookup k (s,t) T.dist
  | x::xs =>
    let u := lookup k (s,x) T.dist
    let v := travel T k x t xs
    let z := radd (width k+1) u.out v.out
    ⟨z.out,u.work+v.work+z.work+8⟩

theorem Data.dist_work (h : Data k T I B) (s t : V) :
    (lookup k (s,t) T.dist).work ≤ readCost k :=
  Nat.le_trans (lookup_work ..) (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.le_trans h.dist_len (Nat.le_add_right ..))) _)

theorem Data.travel_work (h : Data k T I B) (s t : V) (xs : List V) :
    (travel T k s t xs).work ≤ xs.length*travelStep k + readCost k := by
  induction xs generalizing s with
  | nil => simpa [travel] using h.dist_work s t
  | cons v vs ih =>
    have d := h.dist_work s v
    have a := radd_work (width k+1) (lookup k (s,v) T.dist).out (travel T k v t vs).out
    have f := ih v
    simp only [travel,List.length_cons,Nat.succ_mul vs.length]
    unfold travelStep at *
    omega

theorem Data.travel_size (h : Data k T I B) (s t : V) (l : xs.length ≤ k+1) :
    Size (width k) (Orienteering.length I s t xs) :=
  (h.raw.length s t xs).mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ l) _)

theorem Data.travel_correct (h : Data k T I B) (s t : V) (l : xs.length ≤ k+1) :
    Represents (travel T k s t xs).out (Orienteering.length I s t xs) := by
  induction xs generalizing s with
  | nil => exact h.dist s t
  | cons v vs ih =>
    have d := h.dist s v
    have a := d.fits ((h.raw.dist s v).mono (width_ge k))
    have u : vs.length ≤ k+1 := Nat.le_trans (Nat.le_succ _) l
    have c := ih v u
    simp only [travel,Orienteering.length]
    exact radd_correct a (c.fits (h.travel_size (xs := vs) v t u)) d c

end Orienteering.Binary
