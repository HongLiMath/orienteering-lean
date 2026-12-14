import Orienteering.BinaryLocalPoints

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y hi limit η : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool}
    {xs ys : List Rat} {rs ss : List Fraction}

def capAt (T : Tables V) (k : Nat) (p : Fraction) (v : V) :=
  let u := lookup k v T.prize
  let a := less (k+1) zero u.out
  let d := radd (k+0+1+1) p (input 0 1)
  let r := rdiv (k+0+1+k+1) d.out u.out
  (⟨if a.out then r.out else zero,u.work+a.work+d.work+r.work+12⟩ : Eval _)

def capCost (k : Nat) :=
  readCost k+lessCost (k+1)+addCost (k+0+1+1)+cost (k+0+1+k+1)+12

theorem cap_spec (h : Data k T I B) (v : V) (s : Holds k p limit) :
    Holds (2*k+1) (capAt T k p v).out
      (if 0 < I.w v then (limit+1)/I.w v else 0) ∧ (capAt T k p v).work ≤ capCost k := by
  obtain ⟨u,c⟩ := read_weight h v
  have a := s.add (Holds.of_input (Size.one 0)) (Nat.le_refl _)
  simp only [capAt,(Holds.zero k).lt u,less_work,capCost]
  constructor
  · split
    · exact (a.div u (Nat.le_refl _)).mono (by omega)
    · exact Holds.zero _
  · refine Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add_right c _) (radd_work ..)) ?_) _
    exact Op.work .div _ _ _

def upper (T : Tables V) (k : Nat) (p : Fraction) :=
  highest (2*k+1) (capAt T k p) T.vertices

def upperCost (k : Nat) := highestCost (2*k+1) k (capCost k)

theorem upper_spec (h : Data k T I B) (s : Holds k p limit) :
    Holds (2*k+1) (upper T k p).out (Growth.upper I limit) ∧
    (upper T k p).work ≤ upperCost k := by
  simp only [upper,Growth.upper,h.vertices]
  exact ⟨highest_holds (fun v => (cap_spec h v s).1) _,
    highest_work _ (fun v => (cap_spec h v s).2) h.size⟩

end Forest

end Orienteering.Binary
