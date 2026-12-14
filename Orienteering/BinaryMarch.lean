import Orienteering.BinaryInterior

namespace Orienteering.Binary

open Bits
variable {k m n b c j l i : Nat} {a b₀ x y u t : Rat} {p q r : Fraction}

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Tables V}
  {B R : Rat} {s v z : V}

open Refine Growth.Completion.Restricted.Series.Loops
open Regions Regions.Search Regions.Search.Evaluation
variable {a₀ b₁ : V} {ps : List (Port V)} {w : Nat}
  {net : Program.Network V} {e : DP.Arc V} {g : DP.Graph V}


variable {Z : Net V} {book : Book V} {H K : Nat}

variable {xs ys : List V} {o : Proposal V} {L : DP.Labels V}
    {j₀ : Nat} {offs : List (Proposal V)}


/-- Candidates inside a table may have repeated vertices. The width
is chosen for the full list of visits, before any simplification. -/
def march (T : Tables V) (k w : Nat) (s t : V) : List V → Eval Fraction
  | [] => lookup k (s,t) T.dist
  | x::xs =>
    let u := lookup k (s,x) T.dist
    let v := march T k w x t xs
    let z := radd (w+1) u.out v.out
    ⟨z.out,u.work+v.work+z.work+8⟩

def marchCost (k w m : Nat) := m*(readCost k + addCost (w+1) + 8)+readCost k

theorem Data.march_holds (h : Data k T I B) (s t : V)
    (l : (k+1)*xs.length+k ≤ w) :
    Holds ((k+1)*xs.length+k) (march T k w s t xs).out (Orienteering.length I s t xs) := by
  induction xs generalizing s with
  | nil => simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add] using h.dist_holds s t
  | cons x xs ih =>
    simp only [List.length_cons,Nat.mul_succ] at l
    have p := ih x (by omega)
    simp only [List.length_cons,Nat.mul_succ,march,Orienteering.length]
    exact ((h.dist_holds s x).add p (by omega : k+((k+1)*xs.length+k)+1 ≤ w)).mono (by omega)

theorem Data.march_work (h : Data k T I B) (s t : V) (w : Nat) (l : xs.length ≤ m) :
    (march T k w s t xs).work ≤ marchCost k w m := by
  refine Nat.le_trans (m := marchCost k w xs.length) ?_
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) _)
  clear l
  induction xs generalizing s with
  | nil => simpa [march,marchCost] using h.dist_work s t
  | cons x xs ih =>
    have d := h.dist_work s x
    have v := ih x
    have r := radd_work (w+1) (lookup k (s,x) T.dist).out (march T k w x t xs).out
    simp only [march,marchCost,List.length_cons,Nat.succ_mul xs.length]
    unfold marchCost at v
    omega

def listCost (k m : Nat) :=
  k*(m*(2*(k+1))+1+readCost k+addCost (width k+1)+8)+1

theorem Data.list_work (h : Data k T I B) (l : xs.length ≤ m) :
    (Binary.collect T k xs T.vertices).work ≤ listCost k m := by
  let rate := m*(2*(k+1))+1+readCost k+addCost (width k+1)+8
  have aux (ys : List V) :
      (Binary.collect T k xs ys).work ≤ ys.length*rate+1 := by
    induction ys with
    | nil => simp [Binary.collect]
    | cons v vs ih =>
      have z := Nat.le_trans (occurs_work k v xs)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) 1)
      have a : (lookup k v T.prize).work ≤ readCost k := Nat.le_trans (lookup_work ..)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _
          (Nat.le_trans h.prize_len (Nat.le_add_left ..))) _)
      have d := radd_work (width k+1)
        (if (occurs k v xs).out then (lookup k v T.prize).out else zero)
        (Binary.collect T k xs vs).out
      simp only [Binary.collect,List.length_cons,Nat.succ_mul vs.length]
      unfold rate at *
      omega
  rw [h.vertices]
  exact Nat.le_trans (aux _) (Nat.add_le_add_right (Nat.mul_le_mul_right _ h.size) _)

end Orienteering.Binary
