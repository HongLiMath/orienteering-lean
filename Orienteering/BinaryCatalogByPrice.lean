import Orienteering.BinaryCatalogBlocks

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

def byPrice (T : Tables V) (k j : Nat) (flags : List V) (q : Fraction) (m : Nat)
    (p : Fraction) :=
  let ts := Forest.moments k q m
  let v := many (blocks T k (k+k) j flags p) ts.out
  (⟨v.out,ts.work+v.work+4⟩ : Eval _)

def priceCost (k j : Nat) :=
  Forest.momentsCost k+manyCost (k+1) (blocksCost k (k+k) j) k+4

def testsAt (I : Instance V) (A : V → Bool) (η : Rat) (m : Nat) (x : Rat) :=
  (Param.moments η m).flatMap fun t => I.vertices.map (Cuts.mask (Growth.sample I A x t))

theorem by_price (d : Data k T I B) (a : Forest.Flags k flags A) (v : Holds j p x)
    (s : Holds k q η) (e : m ≤ k) :
    Paired (Forest.Flags k) (byPrice T k j flags q m p).out (testsAt I A η m x) ∧
    (byPrice T k j flags q m p).work ≤ priceCost k j ∧
    (testsAt I A η m x).length ≤ (k+1)*k := by
  obtain ⟨h,c⟩ := Forest.moments_spec s e
  have l := Forest.moments_len η e
  have n (t : Rat) : (I.vertices.map (Cuts.mask (Growth.sample I A x t))).length ≤ k := by
    rw [List.length_map]
    exact d.size
  obtain ⟨r,b⟩ := paired_many (f:=blocks T k (k+k) j flags p)
    (g:=fun t => I.vertices.map (Cuts.mask (Growth.sample I A x t))) (Q:=Forest.Flags k)
    (m:=blocksCost k (k+k) j) (k:=k) h l (fun _ t _ z =>
      ⟨(blocks_spec d a v z).1,(blocks_spec d a v z).2,n t⟩)
  refine ⟨r,Nat.add_le_add_right (Nat.add_le_add c b) _,?_⟩
  unfold testsAt
  exact Nat.le_trans (flat_bound (fun y _=>n y)) (Nat.mul_le_mul_right _ l)

end Catalog

end Orienteering.Binary
