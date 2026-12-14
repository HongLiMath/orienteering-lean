import Orienteering.BinaryInterpolatePoly

namespace Orienteering.Binary

namespace Reserves
open Bits Growth Growth.Param
open Discount (Trip)
open Growth.Completion.Restricted.Series.Loops (Scheme)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
open Forest (Journal DescribesRun)
variable {k m n b c j l i w h t N K D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B x y g η : Rat} {p q : Fraction}
    {f : Journal V} {a : Growth.Record V} {A base : V → Bool}
    {cfg : Scheme V} {plan : Completion.Plan V}
    {es : List (V × V)} {xs : List V} {tree : Wood V} {s : Discount.Block V}
    {θ : Rat × Rat}

def reaches (T : Tables V) (k w : Nat) (q : Fraction) (x y : V) :=
  let d := lookup k (x,y) T.dist
  let a := atMost (w+1) q d.out
  (⟨(a.out,d.out),d.work+a.work+6⟩ : Eval _)

def reachesCost (k w : Nat) := readCost k+(lessCost (w+1)+2)+6

theorem reaches_spec (u : Data k T I B) (z : Holds w q g) (e : k ≤ w) (x y : V) :
    let r := reaches T k w q x y
    (r.out.1 = true ↔ g ≤ I.d x y) ∧ Holds k r.out.2 (I.d x y) ∧
      r.work ≤ reachesCost k w := by
  have d := u.dist_holds x y
  refine ⟨z.le (d.mono e),d,?_⟩
  simp only [reaches,atMost,less_work,reachesCost]
  exact Nat.add_le_add_right (Nat.add_le_add_right (u.dist_work ..) _) _

def far (T : Tables V) (k w j : Nat) (s : Discount.Block V) (q : Fraction) (x : V) :=
  let v := T.vertices.find? (fun y => s.mask y && (reaches T k w q x y).out.1)
  (⟨v,(T.vertices.length+1)*(j+reachesCost k w+8)⟩ : Eval _)

def farCost (k w j : Nat) := (k+1)*(j+reachesCost k w+8)

theorem far_spec (u : Data k T I B) (z : Holds w q g) (e : k ≤ w)
    (s : Discount.Block V) (x : V) (j : Nat) :
    (far T k w j s q x).out = Discount.Reserve.farPoint I s g x ∧
      (far T k w j s q x).work ≤ farCost k w j := by
  have a : (fun y => (reaches T k w q x y).out.1) =
      (fun y => decide (g ≤ I.d x y)) := by
    funext y
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact (reaches_spec u z e x y).1
  have eq (y : V) : (reaches T k w q x y).out.1 = decide (g ≤ I.d x y) := congrFun a y
  simp only [far,Discount.Reserve.farPoint,farCost,u.vertices,eq]
  exact ⟨trivial,Nat.mul_le_mul_right _ (Nat.succ_le_succ u.size)⟩

end Reserves

end Orienteering.Binary
