import Orienteering.BandAxisStored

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


omit [DecidableEq V] in
theorem Slice.after (S : Slice I a R l r x u v w y fs hs ts gs) (m : e ∈ Grid.pairs (chain x (fs++(hs++(ts++gs)))))
    (lo : l ≤ I.d a e.1) (ge : r+12*R ≤ I.d a e.1) :
    e ∈ Grid.pairs (chain w gs) := by
  have h := last_part S.start.left (hs++(ts++gs))
  have k := (last_part S.stop.left (ts++gs)).trans h
  have m₁ := S.start.late S.nd m lo
  have m₂ := S.stop.late (S.nd.sublist h.sublist) m₁ (by have := S.pos; grind)
  exact S.next.late (S.nd.sublist k.sublist) m₂ ge

omit [DecidableEq V] in
theorem Crossing.upper (c : Crossing I a R l x u y fs gs)
    (nn : 0 ≤ R) (ne : fs ≠ []) (m : z ∈ chain x fs) : I.d a z ≤ l+6*R := by
  by_cases eq : z = u
  · rw [eq]; exact (c.bound ne).2
  have := c.before z m eq
  grind

omit [DecidableEq V] in
theorem Slice.gap_band (S : Slice I a R l r x u v w y fs hs ts gs) (ne : ts ≠ []) (m : z ∈ chain v ts) :
    r-R ≤ I.d a z ∧ I.d a z ≤ r+18*R := by
  have pos := Rat.le_of_lt S.pos
  have e : ts++gs ≠ [] := by simp [ne]
  have low := S.stop.stop.resolve_right e
  have lim := limited_infix S.lim (((first_part v ts gs).trans
    (last_part S.stop.left _)).trans (last_part S.start.left _))
  have l := Strip.right_bound pos lim m
  have h := S.next.upper pos ne m
  grind

omit [DecidableEq V] in
theorem Slice.sides (S : Slice I a R l r x u v w y fs hs ts gs) (pre : l+32*R ≤ I.d a e.1) (small : β ≤ γ)
    (clear : Quiet I a β (32*R) r (chain x (fs++(hs++(ts++gs)))))
    (m : e ∈ significant I a γ (chain x (fs++(hs++(ts++gs))))) :
    (I.d a e.1 ≤ r-32*R ∧ e ∈ significant I a γ (chain u hs)) ∨
    (r+32*R ≤ I.d a e.1 ∧ e ∈ significant I a γ (chain w gs)) := by
  obtain ⟨mem,bad,big⟩ := significant_iff.mp m
  have pos := S.pos
  have d := S.lim _ mem bad
  have right := I.triangle a e.1 e.2
  have eq := clear e (significant_iff.mpr ⟨mem,bad,by grind⟩)
  rcases eq with left|right
  · exact .inl ⟨left,significant_iff.mpr
      ⟨S.in_window mem (by grind) (by grind),bad,big⟩⟩
  exact .inr ⟨right,significant_iff.mpr ⟨S.after mem (by grind) (by grind),bad,big⟩⟩

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
