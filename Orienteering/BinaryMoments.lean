import Orienteering.BinaryPricePoly

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y hi limit η : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool}
    {xs ys : List Rat} {rs ss : List Fraction}

def gridWidth (k : Nat) := k+k+k+searchBits k (k+k) (2*k+1)

theorem read_weight (h : Data k T I B) (v : V) :
    Holds k (lookup k v T.prize).out (I.w v) ∧ (lookup k v T.prize).work ≤ readCost k :=
  ⟨⟨h.prize _,h.raw.prize _⟩,Nat.le_trans (lookup_work ..)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_trans h.prize_len (Nat.le_add_left ..))) _)⟩

def moment (k : Nat) (p : Fraction) (i : Nat) :=
  let a := rmul (k+k+1) (input k (i:Rat)) p
  (⟨a.out,a.work+unaryCost k+4⟩ : Eval _)

def momentCost (k : Nat) := mulCost (k+k+1)+unaryCost k+4

theorem moment_spec (u : Holds k p η) (d : i ≤ k) :
    Holds (k+k) (moment k p i).out ((i:Rat)*η) ∧ (moment k p i).work ≤ momentCost k := by
  simp only [moment,momentCost]
  exact ⟨(Holds.of_input (Size.index d)).mul u (Nat.le_refl _),
    Nat.add_le_add_right (Nat.add_le_add_right (rmul_work ..) _) _⟩

def moments (k : Nat) (p : Fraction) (m : Nat) :=
  let a := visit (moment k p) (List.range (m+1))
  (⟨a.out,a.work+8*(m+1)⟩ : Eval _)

def momentsCost (k : Nat) := visitCost (k+1) (momentCost k)+8*(k+1)

theorem moments_spec (u : Holds k p η) (e : m ≤ k) :
    Paired (Holds (k+k)) (moments k p m).out (Param.moments η m) ∧
    (moments k p m).work ≤ momentsCost k := by
  have l : (List.range (m+1)).length ≤ k+1 := by simp [e]
  have g (i : Nat) (d : i ∈ List.range (m+1)) : i ≤ k :=
    Nat.le_trans (Nat.le_of_lt_succ (List.mem_range.mp d)) e
  exact ⟨visit_same (fun i d => (moment_spec u (g i d)).1),
    Nat.add_le_add (visit_work (fun i d => (moment_spec u (g i d)).2) l)
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ e))⟩

theorem moments_len (η : Rat) (e : m ≤ k) : (Param.moments η m).length ≤ k+1 := by
  simp [Param.moments,e]

end Forest

end Orienteering.Binary
