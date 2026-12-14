import Orienteering.BinaryCatalogFront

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

open Refine Discount.Carve.Band.Boundary.Generate

theorem paired_eq {X : Type} {ls ts : List X} (h : Paired Eq ls ts) : ls = ts := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [e,ih]

def byPair (T : Tables V) (k b : Nat) (orig u v : V) (q a : Fraction)
    (us Ds : List (List V)) :=
  many (fun D => visit (front T k b orig u v q a D) us) Ds

def byPairCost (k b n m c : Nat) :=
  manyCost (listBound n m) (visitCost c (frontCost k b m)) c

theorem by_pair (d : Data k T I B) (bp : Holds k q β) (rp : Holds k a ρ)
    (f : Paired (Forest.Flags b) us fs) (s : fs.length ≤ c) (m : Nat) (orig u v : V) :
    let r := byPair T k b orig u v q a us (words I.vertices m)
    let zs := (words I.vertices m).flatMap fun D =>
      fs.map fun φ => Port.mk v (adjustedFront I orig u v β ρ D φ)
    Paired Eq r.out zs ∧ r.work ≤ byPairCost k b I.vertices.length m c ∧
      zs.length ≤ listBound I.vertices.length m * c := by
  apply many_of (words_size ..)
  intro D mem
  obtain ⟨r,t⟩ := visit_spec (f:=front T k b orig u v q a D)
    (g:=fun φ=>Port.mk v (adjustedFront I orig u v β ρ D φ)) (Q:=Eq)
    (m:=frontCost k b m) f (fun _ _ e =>
      front_spec d bp rp (Discount.Landmark.word_length mem) e orig u v) s
  exact ⟨r,t,by rw [List.length_map]; exact s⟩

end Catalog

end Orienteering.Binary
