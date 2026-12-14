import Orienteering.BinaryPriceRows

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y hi limit η : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool}
    {xs ys : List Rat} {rs ss : List Fraction}

def localPoints (T : Tables V) (k : Nat) (flags : List V) (p q r : Fraction) (m : Nat) :=
  let ts := moments k r m
  let a := many (breaksAt T k ts.out) T.vertices
  let d := visit (limitAt T k q) T.vertices
  let e := many (switches T k flags p) ts.out
  let ls := a.out++d.out++e.out
  (⟨ls,ts.work+a.work+d.work+e.work+16*(ls.length+1)⟩ : Eval _)

def localCost (k : Nat) :=
  momentsCost k+manyCost k (breaksAtCost k) (k+1)+visitCost k (limitCost k)+
    manyCost (k+1) (switchesCost k) (Param.testCount k)+16*(Param.pointCount k+1)

theorem local_spec (h : Data k T I B) (d : Flags k flags A)
    (u : Holds (2*k+1) p hi) (a : 0 ≤ hi)
    (v : Holds k q limit) (s : Holds k r η) (le : m ≤ k) :
    let z := localPoints T k flags p q r m
    Paired (Holds (gridWidth k)) z.out (Param.localPoints I A hi limit η m) ∧
    z.work ≤ localCost k ∧ (Param.localPoints I A hi limit η m).length ≤ Param.pointCount k := by
  obtain ⟨ts,c⟩ := moments_spec s le
  obtain ⟨x,ca⟩ := breaks_spec h ts le
  obtain ⟨y,cb⟩ := limit_list h v
  obtain ⟨z,cc⟩ := switches_all h d u a ts le
  have e : Paired (Holds (gridWidth k)) (localPoints T k flags p q r m).out
      (Param.localPoints I A hi limit η m) := (x.append y).append z
  have l := Param.point_count h.size le A hi limit η
  have len := Nat.le_trans (Nat.le_of_eq e.length) l
  have w := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c ca) cb) cc
  exact ⟨e,Nat.add_le_add w (Nat.mul_le_mul_left 16 (Nat.succ_le_succ len)),l⟩

end Forest

end Orienteering.Binary
