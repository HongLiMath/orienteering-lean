import Orienteering.BinaryCatalogMute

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

def ends (u : V) (xs ys : List V) : DP.Labels V :=
  ⟨fun _ => u,fun i => if i = 0 then xs else ys⟩

omit [DecidableEq V] in
theorem past_size (s : I.vertices.length ≤ k) (orig : V) (lo : Strip.State V) :
    (Strip.past I orig lo).length ≤ k := by
  cases lo
  · exact Nat.zero_le _
  · exact s
  · exact Nat.le_trans (List.length_filter_le ..) s
  · exact Nat.le_trans (List.length_filter_le ..) s

def region (par : Parameters) (I : Instance V) (orig u v : V) (g ρ : Rat)
    (nn : 0 ≤ β) (lo hi : Strip.State V) (guess : Guess V) :=
  interior (space par I orig u v g β nn guess) u v ρ (betweenStates I orig lo hi)

theorem inner_data (par : Parameters) (I : Instance V) (orig u v : V) (g ρ : Rat)
    (nn : 0 ≤ β) (lo hi : Strip.State V) (guess : Guess V) :
    let L := ends u (Strip.past I orig lo) (Strip.past I orig hi)
    let K := data par I L 0 1 orig v g β nn guess
    Cuts.muted K (far K u v ρ) = region par I orig u v g ρ nn lo hi guess := by
  dsimp only
  rw [data_eq]
  let J := space par I orig u v g β nn guess
  let P := betweenStates I orig lo hi
  have eq : SameOutside J u v ρ P P := fun _ _ _ => rfl
  exact same_interior eq

end Catalog

end Orienteering.Binary
