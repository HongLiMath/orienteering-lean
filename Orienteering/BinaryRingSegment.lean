import Orienteering.BinaryRingCharges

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
open Discount.Reserve Discount.Recovery
open Flow (Charge)
variable {r : Charge V} {rs : List (Charge V)} {ss : List (Discount.Block V)}

def firstWidth (k b : Nat) := b+(k+1)*k+k

def first (T : Tables V) (k w j : Nat) (I : Instance V) (tree : Wood V) (q : Fraction)
    (base : V → Bool) (s : Discount.Block V) : Eval (Option (Slice V)) :=
  let scan := (k+1)*(j+8)
  match startPoint I base s with
  | none => ⟨none,scan⟩
  | some x =>
    let z := far T k w j s q x
    match z.out with
    | none => ⟨none,scan+z.work⟩
    | some y =>
      let r := Rounding.followTree I tree x y I.vertices.length
      let t := stop T k w x q r.out
      ⟨some ⟨s,t.out⟩,scan+z.work+r.work+t.work+8⟩

def firstCost (k w j : Nat) :=
  (k+1)*(j+8)+farCost k w j+Rounding.bridgeCost (3*k)+stopCost k w k+8

theorem to_stop (u : Data k T I B) (z : Holds b q g) (l : es.length ≤ I.vertices.length)
    (x : V) :
    let w := firstWidth k b
    (stop T k w x q es).out = stopAt I x g es ∧
    (stop T k w x q es).work ≤ stopCost k w k := by
  have m := Nat.le_trans l u.size
  have h := Nat.mul_le_mul_left (k+1) m
  obtain ⟨e,t⟩ := stop_spec u z (es:=es) (w:=firstWidth k b) (by unfold firstWidth;omega) x
  exact ⟨e,Nat.le_trans t (Nat.add_le_add_right (Nat.mul_le_mul_right _ m) _)⟩

theorem first_spec (u : Data k T I B) (z : Holds b q g) (l : tree.links.length ≤ 3*k)
    (base : V → Bool) (s : Discount.Block V) (j i : Nat) :
    let w := firstWidth k b
    (first T k w j I tree q base s).out = (Evaluation.firstSlice I tree g base i s).out ∧
      (first T k w j I tree q base s).work ≤ firstCost k w j := by
  have d : b ≤ firstWidth k b := by unfold firstWidth;omega
  have e : k ≤ firstWidth k b := Nat.le_add_left ..
  have n := u.size
  have h : I.vertices.length ≤ 3*k := by omega
  simp only [first,Evaluation.firstSlice,firstCost]
  cases startPoint I base s with
  | none => exact ⟨rfl,by simp only;omega⟩
  | some x =>
    obtain ⟨eq,t⟩ := far_spec u (z.mono d) e s x j
    simp only [eq]
    cases farPoint I s g x with
    | none => exact ⟨rfl,by simp only;omega⟩
    | some y =>
      obtain ⟨le,f⟩ := Rounding.follow_le h l x y I.vertices.length
      have r : (Rounding.followTree I tree x y I.vertices.length).work ≤
          Rounding.bridgeCost (3*k) :=
        Nat.le_trans f (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)
      obtain ⟨a,v⟩ := to_stop u z le x
      simp only [a]
      exact ⟨trivial,by omega⟩

end Reserves

end Orienteering.Binary
