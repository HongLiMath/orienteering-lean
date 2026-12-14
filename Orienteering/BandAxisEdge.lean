import Orienteering.BandAxisSlice

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Series.Landmarks
variable {R W : Rat} {q k h : Nat} {xs ys pre post : List V} {u : V} {p : V → Prop}
  {r : Node V n}

/-- Include both endpoints. This convention also works for the hull
of a ball containing a single original vertex. -/
def refined (n : Nat) : List V → List (Node V n)
  | [] => []
  | x::xs => .inl x :: Refine.expand n x xs

omit [DecidableEq V] in
theorem refined_pair (n : Nat) (x y : V) (xs : List V) :
    refined n (x::y::xs) = .inl x :: (trail x y n n ++ refined n (y::xs)) := rfl

omit [DecidableEq V] in
theorem edge_dist (I : Instance V) (m : r ∈ trail x y n n) :
    (subdivide I n).d (.inl x) r + (subdivide I n).d r (.inl y) ≤ I.d x y := by
  let J := subdivide I n
  have one : [r].Sublist (trail x y n n) := List.singleton_sublist.mpr m
  have le := along_sub J (.inl x) (one.append_right [.inl y])
  rw [show Strip.along J.d (.inl x :: (trail x y n n ++ [.inl y])) = I.d x y from whole_edge ..] at le
  simpa only [List.singleton_append,Strip.along,Rat.add_zero] using le

omit [DecidableEq V] in
theorem near_edge {z : Node V n} (m : r ∈ trail x y n n)
    (d : I.d x y ≤ R) (h : (subdivide I n).d z r ≤ W) :
    (subdivide I n).d z (.inl x) ≤ W+R ∧ (subdivide I n).d z (.inl y) ≤ W+R := by
  let J := subdivide I n
  have le := edge_dist I m
  have l := J.triangle z r (.inl x)
  have b := J.triangle z r (.inl y)
  have n₁ := J.nonneg (.inl x) r
  have n₂ := J.nonneg r (.inl y)
  rw [J.symm r (.inl x)] at l
  unfold J at *
  grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
