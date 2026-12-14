import Orienteering.BinaryCatalogInterior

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

def inner (par : Parameters) (T : Tables V) (k w : Nat) (orig u v : V) (p q a : Fraction)
    (lo hi : Strip.State V) (guess : Guess V) :=
  let l := oldList T k orig lo
  let r := oldList T k orig hi
  let t := stateTable par T k w orig u v p q l.out r.out guess
  let j := mute t.out w u v a
  (⟨j.out,l.work+r.work+t.work+j.work+8⟩ : Eval _)

def innerCost (par : Parameters) (k w : Nat) :=
  visitCost k (leftCost k)+visitCost k (leftCost k)+stateCost par k w+muteCost w+8

theorem inner_spec (d : Data k T I B) (s : Enough par k w) (gp : Holds k p g)
    (bp : Holds k q β) (rp : Holds k a ρ) (orig u v : V) (nn : 0 ≤ β) (lo hi : Strip.State V)
    (z : Bounded par.M par.U guess) :
    Data w (inner par T k w orig u v p q a lo hi guess).out
      (region par I orig u v g ρ nn lo hi guess) 0 ∧
    (inner par T k w orig u v p q a lo hi guess).work ≤ innerCost par k w := by
  let L := ends u (Strip.past I orig lo) (Strip.past I orig hi)
  have b : (L.past 0).length ≤ k := past_size d.size orig lo
  have c : (L.past 1).length ≤ k := past_size d.size orig hi
  obtain ⟨e₁,t₁⟩ := d.old_spec orig lo
  obtain ⟨e₂,t₂⟩ := d.old_spec orig hi
  obtain ⟨d₀,t₀⟩ := state_table d s gp bp z b c orig v nn
  obtain ⟨d₁,t₃⟩ := mute_spec d₀ (rp.mono s.le) u v
  rw [show Cuts.muted (data par I L 0 1 orig v g β nn guess)
        (far (data par I L 0 1 orig v g β nn guess) u v ρ) =
      region par I orig u v g ρ nn lo hi guess from inner_data ..] at d₁
  simp only [inner,e₁,e₂]
  exact ⟨d₁,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t₁ t₂) t₀) t₃) _⟩

end Catalog

end Orienteering.Binary
