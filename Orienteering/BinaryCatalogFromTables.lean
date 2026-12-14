import Orienteering.BinaryCatalogScanPoly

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
/-- The state lists for all strips and windows are computed by the
algorithm. Neither states nor requests are arguments of this procedure. -/
theorem run_from_tables (par : Parameters) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (T : Tables V) (I : Instance V)
      (k : Nat) (B g β ρ : Rat) (p q a : Fraction) (o v : V) (nn : 0 ≤ β)
      (h : Data k T I B) (u : Holds k p g) (b : Holds k q β) (r : Holds k a ρ),
      let z := run par T k o v p q a (ready h u b r par o v nn)
      z.out = Offers.mk (extraPorts par I o g β ρ nn) []
        (Evaluation.emitted (build par I o v g β ρ nn)) ∧
      z.work ≤ C*(I.vertices.length+k+1)^d := by
  obtain ⟨C,d,u⟩ := Bivariate.uniform (run_poly par)
  refine ⟨C,d,?_⟩
  intro V inst T I k B g β ρ p q a o v nn h f b r
  obtain ⟨e,t⟩ := run_spec h f b r par o v nn (ready h f b r par o v nn)
  exact ⟨e,Nat.le_trans t (u _ _)⟩

end Catalog

end Orienteering.Binary
