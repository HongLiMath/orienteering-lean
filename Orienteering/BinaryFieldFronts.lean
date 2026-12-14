import Orienteering.BinaryFieldFront

namespace Orienteering.Binary

namespace Fields
open Bits Growth Geometry
open Growth.Completion.Restricted.Series
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search (Evaluation.Request)
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B R η L x y : Rat} {p q a : Fraction}
    {xs ys zs lo hi flags : List V} {A φ : V → Bool} {orig u v z : V}
    {test : V → Eval Bool} {rs : List Fraction} {prices : List Rat} 
    {us : List (List V)} {fs : List (V → Bool)}

theorem visit_of {X Y Z : Type} {P : Y → Z → Prop} {f : X → Eval Y} {g : X → Z}
    {ls : List X} (e : ls.length ≤ n) (s : ∀ x ∈ ls, P (f x).out (g x) ∧ (f x).work ≤ c) :
    Paired P (visit f ls).out (ls.map g) ∧ (visit f ls).work ≤ visitCost n c ∧
      (ls.map g).length ≤ n :=
  ⟨visit_same (fun x m => (s x m).1),visit_work (fun x m => (s x m).2) e,by rw [List.length_map];exact e⟩

def all (T : Tables V) (k : Nat) (orig : V) (p : Fraction) (xs : List V) :=
  many (fun u => visit (front T k orig p xs u) T.vertices) T.vertices

def allCost (k n : Nat) := manyCost n (visitCost n (frontCost k)) n

def positions (I : Instance V) (orig : V) (R : Rat) (φ : V → Bool) :=
  I.vertices.flatMap fun u => I.vertices.map fun v => Port.mk v (Cuts.front I orig R φ u v)

theorem all_spec (d : Data k T I B) (h : Holds k p R) (f : Forest.Flags k xs φ) (orig : V) :
    let n := I.vertices.length
    Paired Eq (all T k orig p xs).out (positions I orig R φ) ∧
    (all T k orig p xs).work ≤ allCost k n ∧ (positions I orig R φ).length ≤ n*n := by
  unfold all positions
  rw [d.vertices]
  apply Catalog.many_of (Nat.le_refl _)
  intro u _
  apply visit_of (Nat.le_refl _)
  intro v _
  exact front_spec d h f orig u v

def frontsCost (k n b : Nat) := manyCost b (allCost k n) (n*n)

theorem fronts_spec (d : Data k T I B) (h : Holds k p R) (f : Paired (Forest.Flags k) us fs)
    (l : fs.length ≤ b) (orig : V) :
    let n := I.vertices.length
    let z := many (all T k orig p) us
    let r := fs.flatMap (positions I orig R)
    Paired Eq z.out r ∧ z.work ≤ frontsCost k n b ∧ r.length ≤ b*(n*n) := by
  have e := paired_many (Q:=Eq) (f:=all T k orig p) (g:=positions I orig R)
    (k:=I.vertices.length*I.vertices.length) (m:=allCost k I.vertices.length)
    f l (fun _ _ _ a => all_spec d h a orig)
  refine ⟨e.1,e.2,Nat.le_trans (flat_bound ?_) (Nat.mul_le_mul_right _ l)⟩
  intro a _
  exact (all_spec d h (Forest.flags_list d.size a) orig).2.2

end Fields

end Orienteering.Binary
