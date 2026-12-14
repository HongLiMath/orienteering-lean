import Orienteering.BandAxisSliceRank

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Blocks
open Carve
variable {E p T L W q h k k' : Nat} {s : Carve.Scales p T E}
  {c : Parameters} {R B₀ : Rat} {xs ys : List V} {F : Nat}

open Carve.Band Carve.Band.Boundary
variable {l r b σ γ δ : Rat} {u w : V} {e : V × V} {fs gs hs ds ts : Pairs V}

variable {S : Slice I a R l r x u v w y fs hs ts gs}
  {mid : List (Part V)} {ps : List (Part V)}

variable {plan₀ : Carve.Plan V} {A T₀ : V} {m₀ : Nat}


def Interior (I : Instance V) (a : V) (R β : Rat) (vs : List V) (z : V) :=
  ∃ t, Quiet I a β (32*R) t vs ∧ t ≤ I.d a z ∧ I.d a z ≤ t+18*R

omit [DecidableEq V] in
theorem interior_contact (good : Interior I a R β vs z) (mem : z ∈ vs)
    (rp : 0 < R) (nn : 0 ≤ β) (bound : 5*β ≤ R) (lim : Strip.Limited I a R vs) :
    Contact I a z R β (I.d a z) vs := by
  obtain ⟨t,h,l,r⟩ := good
  refine ⟨rp,nn,bound,by grind,mem,?_,lim⟩
  intro e m
  have := h e m
  grind

omit [DecidableEq V] in
theorem Slice.next_position (S : Slice I a R l r x u v w y fs hs ts gs) (ne : gs ≠ []) :
    r ≤ I.d a w ∧ I.d a w ≤ r+18*R := by
  have p := S.pos
  have lb := S.next.stop.resolve_right ne
  by_cases empty : ts = []
  · have eq := S.next.left
    rw [empty] at eq
    cases eq
    have := S.finishAt
    grind
  have h := (S.next.bound empty).2
  grind

theorem Slice.interior (S : Slice I a R l r x u v w y fs hs ts gs) (tail : Sequence c I a g w y gs ps ds n)
    (rest : ∀ z ∈ markers w y ps, Interior I a R β vs z)
    (left : fs ≠ [] → Quiet I a β (32*R) l vs)
    (right : Quiet I a β (32*R) r vs)
    (plan : Carve.Plan V) (qs : Pairs V) :
    ∀ z ∈ markers x y (Blocks.prepend x u v w fs ts plan qs ps), Interior I a R β vs z := by
  have p := S.pos
  intro z m
  rcases Blocks.classify tail m with ⟨rfl,ne⟩|⟨rfl,ne⟩|⟨rfl,ne⟩|h
  · exact ⟨l,left ne,S.beginAt,by have := (S.start.bound ne).2; grind⟩
  · exact ⟨r,right,S.stop.stop.resolve_right ne,by have := S.finishAt; grind⟩
  · exact ⟨r,right,S.next_position ne⟩
  exact rest _ h

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
