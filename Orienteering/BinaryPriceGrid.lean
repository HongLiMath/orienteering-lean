import Orienteering.BinaryOrderPrices

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y hi limit η : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool}
    {xs ys : List Rat} {rs ss : List Fraction}
variable {J : InputJob} {P : Param.Job} {js : List InputJob} {ps : List Param.Job}

def grid (k : Nat) (js : List InputJob) (p q : Fraction) (m : Nat) :=
  let u := top k p js
  let v := allPoints k u.out p q m js
  let z := ordered (gridWidth k) u.out v.out
  (⟨z.out,u.work+v.work+z.work+10⟩ : Eval _)

def gridCost (k : Nat) :=
  topCost k k+allCost k k+orderCost (gridWidth k) (k*Param.pointCount k)+10

theorem HasJobs.grid_spec (h : HasJobs k js ps) (v : Holds k p limit)
    (s : Holds k q η) (l : m ≤ k) (e : ps.length ≤ k) :
    let z := grid k js p q m
    Paired (Holds (gridWidth k)) z.out (Param.grid ps limit η m) ∧ z.work ≤ gridCost k := by
  obtain ⟨a,c⟩ := h.top_spec v e
  obtain ⟨b,d,n⟩ := h.all_spec a (Param.top_nonnegative ..) v s l e
  have le : 2*k+1 ≤ gridWidth k := by unfold gridWidth searchBits; omega
  obtain ⟨r,u⟩ := ordered_spec (a.mono le) b n
  exact ⟨r,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add c d) u) _⟩

end Forest

end Orienteering.Binary
