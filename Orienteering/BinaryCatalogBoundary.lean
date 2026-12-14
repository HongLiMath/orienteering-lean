import Orienteering.BinaryCatalogAllScans

namespace Orienteering.Binary

namespace Catalog
open Bits Growth Geometry
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b j c l m w n i h t N : Nat} {V : Type} [DecidableEq V]
    {I J : Instance V} {T U : Tables V} {B g β η ρ x y r L : Rat} {p q a : Fraction}
    {xs ys zs flags vs : List V} {A φ : V → Bool} {orig u v z : V}
    {js : List Forest.InputJob} {ps : List Param.Job} {par : Parameters}
    {rs : List Fraction} {prices : List Rat} {us : List (List V)} {fs : List (V → Bool)}
    {guess : Guess V}
variable {lo hi : Strip.State V} {w₀ : Nat} {D : List V}

def boundary (T : Tables V) (k w : Nat) (orig u : V) (q a : Fraction)
    (D : List V) (z : V) :=
  let r := Geometry.read T k
  let y := Geometry.le w (r u z) ⟨a,0⟩
  let t := Geometry.pass w (r orig) ⟨q,0⟩ D (u,z)
  (⟨y.out && t.out,y.work+t.work+4⟩ : Eval _)

def endCost (k w m : Nat) :=
  cmpCost w (readCost k) 0+Geometry.chooseCost m (allowedCost w (readCost k) 0)+4

theorem at_end (d : Data k T I B) (bp : Holds k q β) (rp : Holds k a ρ)
    (l : bandWidth k ≤ w) (z : D.length ≤ m) (orig u : V) :
    Checks (endCost k w m) (boundary T k w orig u q a D) (atEnd I orig u β ρ D) := by
  intro v
  have r := read_spec d
  have f : Positions (I.d orig) k (readCost k) (Geometry.read T k orig) := r orig
  have b : Value k 0 ⟨q,0⟩ β := ⟨bp,Nat.le_refl 0⟩
  have h : Value k 0 ⟨a,0⟩ ρ := ⟨rp,Nat.le_refl 0⟩
  have e : k ≤ w := by unfold Geometry.bandWidth at l; omega
  have y := (r u v).le h e e
  obtain ⟨t,p⟩ := f.pass b l z (u,v)
  simp only [boundary,atEnd,y.eq,t]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add y.work p) _⟩
def frontWidth (k : Nat) := 2+(k+k+1)+k+1+(4+k)+Geometry.bandWidth k

def middle (T : Tables V) (k : Nat) (orig u v : V) (a : Fraction) (z : V) :=
  let w := frontWidth k
  let r := Geometry.read T k orig
  let y := Geometry.times w 2 (Geometry.plus w (r u) (r v))
  let x := Geometry.times w 4 (r z)
  let m := Geometry.le w (Geometry.sub w y ⟨a,0⟩) x
  let t := Geometry.le w x (Geometry.plus w y ⟨a,0⟩)
  (⟨m.out && t.out,m.work+t.work+4⟩ : Eval _)

def middleCost (k : Nat) :=
  let w := frontWidth k
  let c := readCost k
  let j := Geometry.sumCost w (timesCost w (Geometry.sumCost w c c)) 0
  let t := timesCost w c
  cmpCost w j t+cmpCost w t j+4

theorem middle_spec (d : Data k T I B) (rp : Holds k a ρ) (orig u v : V) :
    Checks (middleCost k) (middle T k orig u v a) (atMidpoint I orig u v ρ) := by
  intro z
  let w := frontWidth k
  have t : 2+(k+k+1)+k+1 ≤ w := by unfold w frontWidth;omega
  have l : 4+k ≤ w := by unfold w frontWidth;omega
  have r := read_spec d orig
  have y := ((r u).plus (r v) (show k+k+1 ≤ w by omega)).times (Nat.le_refl 2)
    (show 2+(k+k+1) ≤ w by omega)
  have x := (r z).times (Nat.le_refl 4) l
  have h : Value k 0 ⟨a,0⟩ ρ := ⟨rp,Nat.le_refl 0⟩
  have a₁ := (y.sub h t).le x t l
  have a₂ := x.le (y.plus h t) l t
  constructor
  · apply Bool.eq_iff_iff.mpr
    unfold w at a₁ a₂
    simp only [middle,atMidpoint,Bool.and_eq_true,a₁.truth,a₂.truth,decide_eq_true_eq]
    rfl
  exact Nat.add_le_add_right (Nat.add_le_add a₁.work a₂.work) _

end Catalog

end Orienteering.Binary
