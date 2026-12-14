import Orienteering.BandAxisConvex

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Subdivision

variable {p q : Node V m} {b u w : V} {l r X Y Z W R : Rat} {xs ys : List V}


def backward (I : Instance V) (a x y : V) :=
  2*(I.d a y - I.d a x) < I.d x y

omit [DecidableEq V] in
theorem Chord.at_left (c : Chord I p x y l r)
    (rev : backward (subdivide I m) (.inl a) p q) :
    backward (subdivide I m) (.inl a) (.inl x) q ∨
    backward (subdivide I m) (.inl a) (.inl y) q := by
  unfold backward at rev ⊢
  rw [c.projection] at rev
  rw [Refine.original,Refine.original]
  apply Classical.byContradiction
  intro h
  have d := c.distance q
  have eq := c.fixed ((subdivide I m).d (.inl a) q)
  have t := c.combine (Rat.not_lt.mp (fun z => h (.inl z))) (Rat.not_lt.mp (fun z => h (.inr z)))
  grind

omit [DecidableEq V] in
theorem Chord.at_right (c : Chord I p x y l r)
    (rev : backward (subdivide I m) (.inl a) q p) :
    backward (subdivide I m) (.inl a) q (.inl x) ∨
    backward (subdivide I m) (.inl a) q (.inl y) := by
  unfold backward at rev ⊢
  rw [c.projection,(subdivide I m).symm q p] at rev
  rw [Refine.original,Refine.original,(subdivide I m).symm q (.inl x),
    (subdivide I m).symm q (.inl y)]
  apply Classical.byContradiction
  intro h
  have d := c.distance q
  have eq := c.fixed ((subdivide I m).d (.inl a) q)
  have t := c.combine (Rat.not_lt.mp (fun z => h (.inl z))) (Rat.not_lt.mp (fun z => h (.inr z)))
  grind

omit [DecidableEq V] in
theorem Chord.between (c : Chord I p x y l r) (a : V) :
    let t := (subdivide I m).d (.inl a) p
    (I.d a x ≤ t ∧ t ≤ I.d a y) ∨ (I.d a y ≤ t ∧ t ≤ I.d a x) := by
  dsimp only
  rw [c.projection]
  have hx := c.fixed (I.d a x)
  have hy := c.fixed (I.d a y)
  rcases (Rat.le_total : I.d a x ≤ I.d a y ∨ I.d a y ≤ I.d a x) with le|ge
  · have h₁ := c.combine (Rat.le_refl (a := I.d a x)) le
    have h₂ := c.combine le (Rat.le_refl (a := I.d a y))
    grind
  have h₁ := c.combine ge (Rat.le_refl (a := I.d a y))
  have h₂ := c.combine (Rat.le_refl (a := I.d a x)) ge
  grind

end Subdivision

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
