import Orienteering.BinaryTravel

namespace Orienteering.Binary

open Bits
variable {V X : Type} {I : Instance V} {N H k n b j : Nat} {B : Rat}
  {a s t : V} {xs ys : List V} {ps : List (List V)}

variable [DecidableEq V] {T : Tables V}


def occurs (k : Nat) (x : V) : List V → Eval Bool
  | [] => ⟨false,1⟩
  | v::vs =>
    if x = v then ⟨true,2*(k+1)⟩ else
      let r := occurs k x vs
      ⟨r.out,r.work+2*(k+1)⟩

theorem occurs_iff (k : Nat) (x : V) (xs : List V) :
    (occurs k x xs).out = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [occurs]
  | cons v vs ih =>
    rw [occurs]
    split <;> simp_all

theorem occurs_work (k : Nat) (x : V) (xs : List V) :
    (occurs k x xs).work ≤ xs.length*(2*(k+1))+1 := by
  induction xs with
  | nil => simp [occurs]
  | cons v vs ih =>
    rw [occurs,List.length_cons,Nat.succ_mul vs.length]
    split <;> dsimp only <;> omega

def collect (T : Tables V) (k : Nat) (xs : List V) : List V → Eval Fraction
  | [] => ⟨zero,1⟩
  | v::vs =>
    let u := occurs k v xs
    let p := lookup k v T.prize
    let q := collect T k xs vs
    let z := radd (width k+1) (if u.out then p.out else zero) q.out
    ⟨z.out,u.work+p.work+q.work+z.work+8⟩

theorem Data.prize_size (h : Data k T I B) (xs : List V) (le : ys.length ≤ k) :
    Size (width k) (Orienteering.collect I xs ys) :=
  (h.raw.collect xs ys).mono (Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.le_succ_of_le le)) (Nat.le_add_right ..))

theorem Data.collect_correct (h : Data k T I B) (xs : List V) (le : ys.length ≤ k) :
    Represents (collect T k xs ys).out (Orienteering.collect I xs ys) := by
  induction ys with
  | nil => exact zero_rep
  | cons v vs ih =>
    have l : vs.length ≤ k := Nat.le_trans (Nat.le_succ _) le
    have r := ih l
    have w := r.fits (h.prize_size xs l)
    simp only [collect,Orienteering.collect,occurs_iff]
    split
    · have u := h.prize v
      exact radd_correct (u.fits ((h.raw.prize v).mono (width_ge k))) w u r
    · exact radd_correct (zero_rep.fits (Size.zero (width k))) w zero_rep r

def collectStep (k : Nat) :=
  (k+3)*(2*(k+1))+1 + readCost k + addCost (width k+1) + 8

theorem Data.collect_work (h : Data k T I B) (le : xs.length ≤ k+3) (ys : List V) :
    (collect T k xs ys).work ≤ ys.length*collectStep k + 1 := by
  induction ys with
  | nil => simp [collect]
  | cons v vs ih =>
    have u := Nat.le_trans (occurs_work k v xs)
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) 1)
    have p : (lookup k v T.prize).work ≤ readCost k := Nat.le_trans (lookup_work ..)
      (Nat.add_le_add_right (Nat.mul_le_mul_right _
        (Nat.le_trans h.prize_len (Nat.le_add_left ..))) _)
    have a := radd_work (width k+1)
      (if (occurs k v xs).out then (lookup k v T.prize).out else zero) (collect T k xs vs).out
    simp only [collect,List.length_cons,Nat.succ_mul vs.length]
    unfold collectStep at *
    omega

end Orienteering.Binary
