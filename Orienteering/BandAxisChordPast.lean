import Orienteering.BandAxisChordOrder

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Subdivision

variable {p q : Node V m} {b u w : V} {l r X Y Z W R : Rat} {xs ys : List V}

open RouteTable
variable {lo hi : Strip.State V} {o : List V}


omit [DecidableEq V] in
theorem earlier (le : I.d a x ≤ I.d a y) (mem : y ∈ Strip.past I a lo) :
    x ∈ Strip.past I a lo := by
  cases lo <;> simp only [Strip.past,Strip.side_iff,Strip.leftOf,I.complete,List.not_mem_nil] at mem ⊢ <;> grind

omit [DecidableEq V] in
theorem in_past (ok : Strip.Inside I a lo hi vs) (hp : Supported I p vs t) :
    p ∉ Strip.past (subdivide I m) (.inl a) (up m lo) ∧
      p ∈ Strip.past (subdivide I m) (.inl a) (up m hi) := by
  obtain ⟨x,mx,y,my,l,r,c,_⟩ := hp
  have l₁ := up_inside (ok x mx) m
  have r₁ := up_inside (ok y my) m
  have h := c.between a
  rw [← Refine.original I m a x,← Refine.original I m a y] at h
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨fun m => l₁.1 (earlier l m),earlier r r₁.2⟩
  exact ⟨fun m => r₁.1 (earlier l m),earlier r l₁.2⟩

omit [DecidableEq V] in
theorem refined_inside (pos : 0 ≤ R) (w : WithinStrip I a R x y o)
    (ok : Strip.Inside I a lo hi (route x y o)) (m : Nat) :
    Strip.Inside (subdivide I m) (.inl a) (up m lo) (up m hi)
      (refined m (route x y o)) := by
  have fine : steps_le I (12*R) (route x y o) :=
    strip_fine pos w.limited w.small Rat.le_refl
  exact fun _ mem => in_past ok (support (by grind) fine mem)

omit [DecidableEq V] in
theorem initial_bounds (nn : 0 ≤ ρ) (right : x ∉ Strip.past I a lo)
    (left : y ∈ Strip.past I a hi) :
    Bounds I a x y ρ (Strip.past I a lo) (Strip.past I a hi) := by
  constructor
  · intro z m
    have lt : ¬ I.d a x ≤ I.d a z := fun k => right (earlier k m)
    grind
  intro z lt
  exact earlier (by grind) left

end Subdivision

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
