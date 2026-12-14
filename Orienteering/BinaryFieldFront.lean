import Orienteering.BinaryFieldCropped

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

def keep (T : Tables V) (k : Nat) (orig u v : V) (p : Fraction) (xs : List V) (z : V) :=
  let w := testWidth k
  let r := Geometry.read T k orig
  let c := Geometry.plus w (r u) (r v)
  let x := Geometry.times w 2 (r z)
  let y := Geometry.times w 8 ⟨p,0⟩
  let a := Geometry.lt w x (Geometry.sub w c y)
  let b := Geometry.le w x (Geometry.plus w c y)
  let l := inList k xs z
  let h := inList k xs u
  (⟨a.out || (b.out && decide (l.out = h.out)),a.work+b.work+l.work+h.work+8⟩ : Eval _)

def keepCost (k : Nat) :=
  let w := testWidth k
  let c := readCost k
  let j := sumCost w (sumCost w c c) (timesCost w 0)
  let t := cmpCost w (timesCost w c) j
  t+t+findCost k+findCost k+8

theorem keep_spec (d : Data k T I B) (h : Holds k p R) (f : Forest.Flags k xs φ)
    (orig u v : V) :
    Checks (keepCost k) (keep T k orig u v p xs)
      (fun z => let c := I.d orig u + I.d orig v
                decide (2*I.d orig z < c - 8*R ∨ (2*I.d orig z ≤ c + 8*R ∧ φ z = φ u))) := by
  intro z
  let w := testWidth k
  have t : (k+k+1)+(8+k)+1 ≤ w := by unfold w testWidth;omega
  have s : 2+k ≤ w := by omega
  have r := read_spec d orig
  have c := (r u).plus (r v) (show k+k+1 ≤ w by omega)
  have x := (r z).times (Nat.le_refl 2) s
  have y := (Lanes.base h).times (Nat.le_refl 8) (show 8+k ≤ w by omega)
  have l := x.lt (c.sub y t) s t
  have b := x.le (c.plus y t) s t
  constructor
  · apply Bool.eq_iff_iff.mpr
    unfold w at l b
    simp only [keep,inList_eq,Flow.flag_bit f,Bool.or_eq_true,Bool.and_eq_true,
      l.truth,b.truth,decide_eq_true_eq]
    rfl
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add l.work b.work)
    (inList_work z f.len)) (inList_work u f.len)) _

def front (T : Tables V) (k : Nat) (orig : V) (p : Fraction) (xs : List V) (u v : V) :=
  let z := Geometry.choose (keep T k orig u v p xs) T.vertices
  (⟨Port.mk v z.out,z.work+4⟩ : Eval _)

def frontCost (k : Nat) := Geometry.chooseCost k (keepCost k)+4

theorem front_spec (d : Data k T I B) (h : Holds k p R) (f : Forest.Flags k xs φ)
    (orig u v : V) :
    (front T k orig p xs u v).out = Port.mk v (Cuts.front I orig R φ u v) ∧
    (front T k orig p xs u v).work ≤ frontCost k := by
  have e := Geometry.choose_spec (keep_spec d h f orig u v) d.size
  simp only [front,d.vertices]
  exact ⟨congrArg (Port.mk v) e.1,Nat.add_le_add_right e.2 _⟩

end Fields

end Orienteering.Binary
