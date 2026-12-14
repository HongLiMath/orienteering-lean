import Orienteering.BinaryCatalogByPrice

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

def catalog (T : Tables V) (k : Nat) (flags : List V) (js : List Forest.InputJob)
    (p q : Fraction) (m : Nat) :=
  let xs := pricesAt k js p q m
  let t := many (byPrice T k (sampleWidth (Forest.gridWidth k)) flags q m) xs.out
  (⟨t.out,xs.work+t.work+4⟩ : Eval _)

def catalogCost (k : Nat) :=
  pricesCost k+manyCost (sampleCount k) (priceCost k (sampleWidth (Forest.gridWidth k)))
    ((k+1)*k)+4

theorem catalog_spec (d : Data k T I B) (a : Forest.Flags k flags A) (h : Forest.HasJobs k js ps)
    (v : Holds k p L) (s : Holds k q η) (l : m ≤ k) (e : ps.length ≤ k) :
    Paired (Forest.Flags k) (catalog T k flags js p q m).out (Cuts.catalog I A ps L η m) ∧
      (catalog T k flags js p q m).work ≤ catalogCost k := by
  obtain ⟨t,b,n⟩ := prices_spec h v s l e
  obtain ⟨f,c⟩ := paired_many (f:=byPrice T k (sampleWidth (Forest.gridWidth k)) flags q m)
    (g:=testsAt I A η m) (Q:=Forest.Flags k) (k:=(k+1)*k)
    (m:=priceCost k (sampleWidth (Forest.gridWidth k))) t n (fun _ _ _ a₀=>by_price d a a₀ s l)
  exact ⟨f,Nat.add_le_add_right (Nat.add_le_add b c) _⟩

end Catalog

end Orienteering.Binary
