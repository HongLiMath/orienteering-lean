import Orienteering.BinaryBreaks

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y hi limit η : Rat} {p q r : Fraction}
    {a u v : V} {flags vs : List V} {A : V → Bool}
    {xs ys : List Rat} {rs ss : List Fraction}

def limitAt (T : Tables V) (k : Nat) (p : Fraction) (v : V) :=
  let w := lookup k v T.prize
  let z := ratio k w.out p
  (⟨z.out,w.work+z.work+4⟩ : Eval _)

def limitCost (k : Nat) := readCost k+cost (k+k+k+1)+4

theorem limit_at (h : Data k T I B) (a : Holds k p limit) (v : V) :
    Holds (gridWidth k) (limitAt T k p v).out (limit / I.w v) ∧
    (limitAt T k p v).work ≤ limitCost k := by
  obtain ⟨d,c⟩ := read_weight h v
  obtain ⟨u,t⟩ := ratio_spec d (a.mono (Nat.le_add_right k k))
  exact ⟨u,Nat.add_le_add_right (Nat.add_le_add c t) 4⟩

theorem limit_list (h : Data k T I B) (a : Holds k p limit) :
    Paired (Holds (gridWidth k)) (visit (limitAt T k p) T.vertices).out
      (I.vertices.map fun v => limit / I.w v) ∧
    (visit (limitAt T k p) T.vertices).work ≤ visitCost k (limitCost k) := by
  rw [h.vertices]
  exact ⟨visit_same (fun v _ => (limit_at h a v).1),
    visit_work (fun v _ => (limit_at h a v).2) h.size⟩

def checks (vs : List V) : List (Param.Test V) :=
  vs.map Param.Test.active ++ vs.flatMap fun i => vs.map (Param.Test.linked i)

def switches (T : Tables V) (k : Nat) (flags : List V) (p q : Fraction) :=
  let es := checks T.vertices
  let z := visit (fun e => switch T k (k+k) (2*k+1) flags q e p) es
  (⟨z.out,z.work+16*(es.length+1)⟩ : Eval _)

def switchesCost (k : Nat) :=
  visitCost (Param.testCount k) (switchCost k (k+k) (2*k+1))+16*(Param.testCount k+1)

def switchRow (I : Instance V) (A : V → Bool) (hi t : Rat) :=
  (Param.checks I).map fun e => Param.switch I A t e hi

theorem switches_spec (h : Data k T I B) (d : Flags k flags A)
    (u : Holds (2*k+1) p hi) (a : 0 ≤ hi) (v : Holds (k+k) q t) :
    let z := switches T k flags p q
    Paired (Holds (gridWidth k)) z.out (switchRow I A hi t) ∧
    z.work ≤ switchesCost k ∧ (switchRow I A hi t).length ≤ Param.testCount k := by
  have l : (checks I.vertices).length ≤ Param.testCount k := Param.test_count h.size
  have g (e : Param.Test V) (_ : e ∈ checks I.vertices) :
      Holds (gridWidth k) (switch T k (k+k) (2*k+1) flags q e p).out
        (Param.switch I A t e hi) :=
    (switch_spec h d v u a e).1.mono (Nat.le_add_left ..)
  have c := visit_work (fun e _ => (switch_spec h d v u a e).2) l
  simp only [switches,h.vertices]
  exact ⟨visit_same g,Nat.add_le_add c (Nat.mul_le_mul_left _ (Nat.succ_le_succ l)),
    Nat.le_trans (Nat.le_of_eq (List.length_map ..)) (Param.test_count h.size)⟩

theorem switches_all (h : Data k T I B) (d : Flags k flags A)
    (u : Holds (2*k+1) p hi) (a : 0 ≤ hi)
    (v : Paired (Holds (k+k)) rs (Param.moments η m)) (le : m ≤ k) :
    let z := many (switches T k flags p) rs
    Paired (Holds (gridWidth k)) z.out ((Param.moments η m).flatMap (switchRow I A hi)) ∧
    z.work ≤ manyCost (k+1) (switchesCost k) (Param.testCount k) :=
  paired_many v (moments_len η le) (fun _ _ _ time => switches_spec h d u a time)

end Forest

end Orienteering.Binary
