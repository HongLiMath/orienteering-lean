import Orienteering.BinaryCatalogTwo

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

def scan (par : Parameters) (T : Tables V) (k n : Nat) (orig u v : V) (p q a : Fraction)
    (lo hi : Strip.State V) (guess : Guess V) :=
  let w := Windows.precision par n k
  let f := Geometry.anchors par k T.vertices guess
  let z := inner par T k w orig u v p q a lo hi guess
  let b := Windows.grid par n k p
  let r := catalog z.out w f.out (two T z.out f.out) b.out.1 b.out.2 (countAt par n)
  (⟨r.out,f.work+z.work+b.work+r.work+16⟩ : Eval _)

def scanCost (par : Parameters) (k n : Nat) :=
  let w := Windows.precision par n k
  anchorsCost par k+innerCost par k w+Windows.gridCost w+catalogCost w+16

theorem scan_spec (d : Data k T I B) (gp : Holds k p g)
    (bp : Holds k q β) (rp : Holds k a ρ) (orig u v : V) (nn : 0 ≤ β) (lo hi : Strip.State V)
    (z : Bounded par.M par.U guess) :
    let n := I.vertices.length
    let y := scan par T k n orig u v p q a lo hi guess
    let f := scanInterior par I orig u v g β ρ nn guess (betweenStates I orig lo hi)
    Paired (Forest.Flags (Windows.precision par n k)) y.out f ∧
      y.work ≤ scanCost par k n ∧ f.length ≤ scanBound par n := by
  let n := I.vertices.length
  have h := Windows.enough par n k
  obtain ⟨f,u₀⟩ := anchor_flags d h.le z
  obtain ⟨r,u₁⟩ := inner_spec d h gp bp rp orig u v nn lo hi z
  obtain ⟨l,t,u₂⟩ := Windows.grid_spec gp par n
  have a₀ := jobs (Mixing.widen d h.le) r f
  obtain ⟨e,u₃⟩ := catalog_spec r f a₀ l t (width_count par n k) (width_two par n k)
  exact ⟨e,Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add u₀ u₁) u₂) u₃) _,scan_count ..⟩

end Catalog

end Orienteering.Binary
