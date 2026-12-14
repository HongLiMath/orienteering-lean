import Orienteering.BandBoundary

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}


/-- For a list of windows in decreasing projection order, vertices
of the head have to be visited after every vertex in the tail. -/
def Later (I : Instance V) (a : V) (R : Rat) (xs ys : List V) :=
  ∀ u ∈ xs, ∀ v ∈ ys, I.d a v + R < I.d a u

theorem Later.excludes (later : Later I a R xs ys) (nn : 0 ≤ R)
    (lim : Strip.Limited I a R vs) (m : u ∈ xs) (n : v ∈ ys) :
    u ≠ v ∧ (u,v) ∉ Grid.pairs vs := by
  have := later u m v n
  constructor
  · intro e; subst u; grind
  intro e
  have b := Strip.backtrack nn lim e
  grind

theorem Later.ordered (later : Later I a R xs ys) (nn : 0 ≤ R)
    (lim : Strip.Limited I a R vs) (lx : List.IsInfix xs vs) (ly : List.IsInfix ys vs)
    (m : u ∈ xs) (n : v ∈ ys) : (v,u) ∈ Grid.pairs vs := by
  obtain ⟨ne,no⟩ := later.excludes nn lim m n
  rcases Prefix.has_order (lx.sublist.subset m) (ly.sublist.subset n) with e|e|e
  · exact False.elim (ne e)
  · exact False.elim (no e)
  exact e

end Orienteering.Discount.Carve.Band
