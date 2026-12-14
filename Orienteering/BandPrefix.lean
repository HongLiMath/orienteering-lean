import Orienteering.BandPacking

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

theorem last_mem (tr : Trail x y es) : y ∈ chain x es := by
  induction tr with
  | nil => exact .head _
  | cons _ ih => exact .tail _ ih

theorem ends_mem (m : e ∈ Grid.pairs vs) : e.1 ∈ vs ∧ e.2 ∈ vs := by
  obtain ⟨u,v⟩ := e
  obtain ⟨zs,sub⟩ := between m
  obtain ⟨l,r⟩ := Strip.endpoints (Strip.route_ends u v zs)
  exact ⟨sub.sublist.subset l,sub.sublist.subset r⟩

/-- All earlier pairs must finish before u. Otherwise there is a drop
of at least 2R from u to an endpoint that follows it. -/
theorem pair_before (pos : 0 < R) (lim : Strip.Limited I a R (xs++ys))
    (here : u ∈ xs) (mem : e ∈ Grid.pairs (xs++ys)) (bad : Grid.bad I a e)
    (le : I.d a e.1 + 3*R ≤ I.d a u) : e ∈ Grid.pairs xs := by
  have d := lim e mem bad
  have small := I.triangle a e.1 e.2
  have out : e.2 ∉ ys := by
    intro v
    have h := Strip.backtrack (Rat.le_of_lt pos) lim
      ((Strip.pairs_join xs ys (u,e.2)).mpr (.inr (.inr ⟨here,v⟩)))
    grind
  rcases (Strip.pairs_join xs ys e).mp mem with l|r|b
  · exact l
  · exact False.elim (out (ends_mem r).2)
  exact False.elim (out b.2)

structure Selection (I : Instance V) (a : V) (R : Rat) (vs : List V)
    (qs : List (V × V)) : Prop where
  mem : ∀ e ∈ qs, e ∈ Grid.pairs vs
  bad : ∀ e ∈ qs, Grid.bad I a e
  spaced : Transport.Separated I a R qs

theorem Selection.earlier (pos : 0 < R) (lim : Strip.Limited I a R (xs++ys))
    (here : u ∈ xs) (sel : Selection I a R (xs++ys) ((u,v)::qs)) :
    Selection I a R xs qs := by
  obtain ⟨head,tail⟩ := List.pairwise_cons.mp sel.spaced
  refine ⟨?_,fun e h => sel.bad e (.tail _ h),tail⟩
  intro e h
  exact pair_before pos lim here (sel.mem e (.tail _ h)) (sel.bad e (.tail _ h)) (head e h)

end Orienteering.Discount.Carve.Band
