import Orienteering.BinaryCatalogPrices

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

def block (T : Tables V) (k b j : Nat) (flags : List V) (p q : Fraction) (x : V) :=
  Geometry.choose (fun y => Forest.ask T k b j flags q (.linked y x) p) T.vertices

def blockCost (k b j : Nat) := Geometry.chooseCost k (Forest.askCost k b j)

theorem block_spec (d : Data k T I B) (a : Forest.Flags k flags A) (v : Holds j p x)
    (s : Holds b q y) (u : V) :
    Forest.Flags k (block T k b j flags p q u).out (Cuts.mask (Growth.sample I A x y) u) ∧
      (block T k b j flags p q u).work ≤ blockCost k b j := by
  have e : Checks (Forest.askCost k b j) (fun z => Forest.ask T k b j flags q (.linked z u) p)
      (Cuts.mask (Growth.sample I A x y) u) := fun z => Forest.ask_spec d a s (.linked z u) v
  obtain ⟨h,t⟩ := Geometry.choose_spec e d.size
  simp only [block,d.vertices]
  exact ⟨h.symm ▸ Forest.flags_list d.size _,t⟩

def blocks (T : Tables V) (k b j : Nat) (flags : List V) (p q : Fraction) :=
  visit (block T k b j flags p q) T.vertices

def blocksCost (k b j : Nat) := visitCost k (blockCost k b j)

theorem blocks_spec (d : Data k T I B) (a : Forest.Flags k flags A) (v : Holds j p x)
    (s : Holds b q y) :
    Paired (Forest.Flags k) (blocks T k b j flags p q).out
      (I.vertices.map (Cuts.mask (Growth.sample I A x y))) ∧
    (blocks T k b j flags p q).work ≤ blocksCost k b j := by
  rw [blocks,d.vertices]
  exact ⟨visit_same (fun u _ => (block_spec d a v s u).1),
    visit_work (fun u _ => (block_spec d a v s u).2) d.size⟩

end Catalog

end Orienteering.Binary
