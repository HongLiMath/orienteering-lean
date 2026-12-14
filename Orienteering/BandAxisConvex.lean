import Orienteering.BandAxisChord

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Subdivision

variable {p q : Node V m} {b u w : V} {l r X Y Z W R : Rat} {xs ys : List V}


omit [DecidableEq V] in
theorem Chord.combine (c : Chord I p x y l r) (left : X ≤ Y) (right : Z ≤ W) :
    l*X+r*Z ≤ l*Y+r*W :=
  by
    have h := Rat.mul_le_mul_of_nonneg_left left c.left
    have k := Rat.mul_le_mul_of_nonneg_left right c.right
    grind

omit [DecidableEq V] in
theorem Chord.fixed (c : Chord I p x y l r) (X : Rat) : l*X+r*X = X := by
  rw [← Rat.add_mul,c.sum,Rat.one_mul]

omit [DecidableEq V] in
theorem Chord.distance (c : Chord I p x y l r) (q : Node V m) :
    let J := subdivide I m
    J.d p q ≤ l*J.d (.inl x) q + r*J.d (.inl y) q := by
  intro J
  apply dist_le (Rat.add_nonneg (Rat.mul_nonneg c.left (J.nonneg ..))
    (Rat.mul_nonneg c.right (J.nonneg ..)))
  intro v
  have u := c.combine (range I (.inl x) q v) (range I (.inl y) q v)
  have w := c.combine (range I q (.inl x) v) (range I q (.inl y) v)
  rw [J.symm q (.inl x),J.symm q (.inl y)] at w
  have e := c.fixed (coordOf I q v)
  rw [c.coord]
  rw [show coordOf I (n := m) (.inl x) v = I.d x v from rfl,
    show coordOf I (n := m) (.inl y) v = I.d y v from rfl] at u w
  unfold Prune.Trim.gap
  split <;> grind

omit [DecidableEq V] in
theorem Chord.projection (c : Chord I p x y l r) (a : V) :
    (subdivide I m).d (.inl a) p = l*I.d a x + r*I.d a y := by
  rw [(subdivide I m).symm]
  apply Rat.le_antisymm
  · have h := c.distance (.inl a)
    dsimp only at h
    rw [Refine.original,Refine.original,I.symm x a,I.symm y a] at h
    exact h
  have h := range I p (.inl a) a
  rw [c.coord,I.symm x a,I.symm y a,show coordOf I (n := m) (.inl a) a = 0 from I.diag a] at h
  grind

end Subdivision

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
