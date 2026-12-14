import Orienteering.BinaryCatalogMidpoint

namespace Orienteering.Binary

namespace Catalog
open Bits Growth Geometry
open Growth.Completion.Restricted.Series.Loops
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k b j c l m w n i h t N : Nat} {V : Type}
    {I J : Instance V} {T U : Tables V} {B g β η ρ x y r L : Rat} {p q a : Fraction}
    {xs ys zs flags vs : List V} {A φ : V → Bool} {orig u v z : V}
    {js : List Forest.InputJob} {ps : List Param.Job} {par : Parameters}
    {rs : List Fraction} {prices : List Rat} {us : List (List V)} {fs : List (V → Bool)}
    {guess : Guess V}

def pricesAt (k : Nat) (js : List Forest.InputJob) (p q : Fraction) (m : Nat) :=
  let a := Forest.grid k js p q m
  let b := visit (midpoint (Forest.gridWidth k)) (Forest.neighbors a.out)
  (⟨a.out++b.out,a.work+b.work+16*(a.out.length+1)⟩ : Eval _)

def pricesCost (k : Nat) :=
  Forest.gridCost k+visitCost (Param.gridCount k) (midpointCost (Forest.gridWidth k))+
    16*(Param.gridCount k+1)

def sampleCount (k : Nat) := Param.gridCount k+Param.gridCount k

theorem prices_spec (h : Forest.HasJobs k js ps) (v : Holds k p L) (s : Holds k q η)
    (l : m ≤ k) (e : ps.length ≤ k) :
    let z := pricesAt k js p q m
    let ys := Cuts.samples (Param.grid ps L η m)
    Paired (Holds (sampleWidth (Forest.gridWidth k))) z.out ys ∧
      z.work ≤ pricesCost k ∧ ys.length ≤ sampleCount k := by
  obtain ⟨r,c⟩ := h.grid_spec v s l e
  have t := Param.grid_count (h.params l e) L η
  have u := Nat.le_trans (Nat.le_of_eq r.length) t
  have n := Nat.le_trans (Param.neighbor_length _) t
  obtain ⟨z,b⟩ := visit_spec (f:=midpoint (Forest.gridWidth k))
    (g:=fun e : Rat × Rat => (e.1+e.2)/2) (Q:=Holds (sampleWidth (Forest.gridWidth k)))
    (Forest.neighbors_spec r) (fun _ _ d=>midpoint_spec d) n
  refine ⟨(raise r).append z,Nat.add_le_add (Nat.add_le_add c b)
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ u)),?_⟩
  rw [Cuts.samples,List.length_append,List.length_map]
  exact Nat.add_le_add t n

end Catalog

end Orienteering.Binary
