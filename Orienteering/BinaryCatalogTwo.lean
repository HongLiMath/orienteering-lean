import Orienteering.BinaryCatalogRegion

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

def two (T U : Tables V) (xs : List V) :=
  [Forest.pack T T.vertices, Forest.pack U xs]

theorem jobs (d : Data w T I B) (e : Data w U J 0) (h : Forest.Flags w xs guess.fixed) :
    Forest.HasJobs w (two T U xs) (coreJobs I J guess) := by
  have full : Forest.Flags w T.vertices (fun _ => true) := by
    rw [d.vertices]
    exact ⟨d.size,fun v=>⟨fun _=>rfl,fun _=>I.complete v⟩⟩
  exact .cons (.make d full) (.cons (.make e h) .nil)

theorem width_two (par : Parameters) (n k : Nat) :
    2 ≤ Windows.precision par n k := by
  have b := (Windows.enough par n k).outer
  unfold Geometry.outerWidth at b
  omega

theorem width_count (par : Parameters) (n k : Nat) :
    countAt par n ≤ Windows.precision par n k := by
  unfold Windows.precision
  omega

theorem anchor_flags (d : Data k T I B) (s : k ≤ w) (z : Bounded par.M par.U guess) :
    Forest.Flags w (Geometry.anchors par k T.vertices guess).out guess.fixed ∧
      (Geometry.anchors par k T.vertices guess).work ≤ anchorsCost par k := by
  rw [d.vertices]
  obtain ⟨a,b⟩ := Geometry.anchors_spec d.size z
  rw [a]
  exact ⟨Forest.flags_list (Nat.le_trans d.size s) _,b⟩

end Catalog

end Orienteering.Binary
