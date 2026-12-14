import Orienteering.BinaryLiftCycle

namespace Orienteering.Binary

namespace Flow
namespace Rounding
open Bits
variable {k b c j l n m t w h i r : Nat} {V E W : Type}
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    {I : Instance V} {T : Tables V} {B x y : Rat} {p q : Fraction}
    {es us : List E} {a e : E} {ends : E → W × W} {d f g : E → Rat}
    {v : W} {bs : List (Discount.Block V)} {zs : List (Charge V)}
    {z : Charge V} {s : Discount.Block V}
variable {xs ys : Values E} {read : E → Eval Fraction}

def openBit (k n b : Nat) (xs : Values E) (e : E) :=
  let a := fetch k n xs e
  let x := equal (b+1) a.out zero
  let y := equal (b+1) a.out (input 0 1)
  (⟨decide (x.out ≠ true ∧ y.out ≠ true),a.work+x.work+y.work+8⟩ : Eval _)

def openCost (k n b : Nat) := fetchCost k n+cost (b+1)+cost (b+1)+8

theorem Fits.open_spec (d : Fits k n b xs es f) (m : e ∈ es) :
    (openBit k n b xs e).out = Discount.openArc f e ∧
    (openBit k n b xs e).work ≤ openCost k n b := by
  have c := d.atKey e m
  have one := (Holds.of_input (Size.one 0)).mono (Nat.zero_le b)
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [openBit,Discount.openArc,decide_eq_true_eq,ne_eq,c.eq (Holds.zero b),c.eq one]
  · simp only [openBit,openCost]
    have v := fetch_work k d.short e
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add v
      (Rel.work .eq _ _ zero)) (Rel.work .eq _ _ (input 0 1))) _

def select (test : E → Eval Bool) : List E → Eval (List E)
  | [] => ⟨[],1⟩
  | x::xs =>
    let a := test x
    let v := select test xs
    ⟨if a.out then x::v.out else v.out,a.work+v.work+6⟩

def selectCost (n m : Nat) := n*(m+6)+1

omit [DecidableEq E] in
theorem select_spec {test : E → Eval Bool} {P : E → Bool} (l : es.length ≤ n)
    (d : ∀ x ∈ es, (test x).out = P x ∧ (test x).work ≤ m) :
    (select test es).out = es.filter P ∧ (select test es).work ≤ selectCost n m := by
  induction es generalizing n with
  | nil => exact ⟨rfl,by simp [select,selectCost]⟩
  | cons x xs ih =>
    cases n with
    | zero => simp at l
    | succ n =>
      obtain ⟨⟨u,a⟩,t⟩ := List.forall_mem_cons.mp d
      obtain ⟨s,c⟩ := ih (Nat.le_of_succ_le_succ l) t
      simp only [select,List.filter_cons,u,s,selectCost,Nat.succ_mul n,true_and]
      unfold selectCost at c
      omega

end Rounding

end Flow

end Orienteering.Binary
