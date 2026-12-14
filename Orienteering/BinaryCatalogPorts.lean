import Orienteering.BinaryCatalogExtra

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

def ports (par : Parameters) (T : Tables V) (k : Nat) (orig v : V) (p q a : Fraction) :=
  let b := borderList T k orig v
  let u := extra par T k orig p q a
  (⟨(u.out,b.out++u.out),b.work+u.work+8*(b.out.length+1)⟩ : Eval _)

def portsCost (par : Parameters) (k n : Nat) :=
  borderCost k+extraCost par k n+8*(Strip.space n+1)

theorem ports_spec (d : Data k T I B) (gp : Holds k p g) (bp : Holds k q β)
    (rp : Holds k a ρ) (par : Parameters) (orig v : V) (nn : 0 ≤ β) :
    let z := ports par T k orig v p q a
    z.out.1 = extraPorts par I orig g β ρ nn ∧ z.out.2 = (build par I orig v g β ρ nn).ports ∧
      z.work ≤ portsCost par k I.vertices.length := by
  obtain ⟨h,t⟩ := d.border_spec orig v
  obtain ⟨e,c⟩ := extra_spec d gp bp rp par orig nn
  have l : (borders I orig v).length ≤ Strip.space I.vertices.length := by
    rw [borders,List.length_map]
    exact Strip.states_le I
  simp only [ports,h,e]
  exact ⟨trivial,rfl,Nat.add_le_add (Nat.add_le_add t c)
    (Nat.mul_le_mul_left 8 (Nat.succ_le_succ l))⟩

def Ready (par : Parameters) (T : Tables V) (k : Nat) (orig v : V) (p q a : Fraction) :=
  let ps := (ports par T k orig v p q a).out.2
  Windows.Sound (Windows.precision par T.vertices.length k)
    (Windows.fromPorts par T k orig v p q ps).out

theorem ready (d : Data k T I B) (gp : Holds k p g) (bp : Holds k q β)
    (rp : Holds k a ρ) (par : Parameters) (orig v : V) (nn : 0 ≤ β) :
    Ready par T k orig v p q a := by
  unfold Ready
  rw [(ports_spec d gp bp rp par orig v nn).2.1]
  exact Windows.ready d gp bp par orig v ρ nn

end Catalog

end Orienteering.Binary
