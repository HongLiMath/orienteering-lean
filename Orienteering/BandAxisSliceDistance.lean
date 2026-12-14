import Orienteering.BandAxisSelectSlice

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
theorem Slice.inside (S : Slice I a R l r x u v w y fs hs ts gs) : List.IsInfix (chain u hs) (chain x (fs++(hs++(ts++gs)))) :=
  (first_part ..).trans (last_part S.start.left _)

omit [DecidableEq V] in
theorem Slice.tail (S : Slice I a R l r x u v w y fs hs ts gs) : List.IsInfix (chain w gs) (chain x (fs++(hs++(ts++gs)))) :=
  ((last_part S.next.left _).trans (last_part S.stop.left _)).trans
    (last_part S.start.left _)

omit [DecidableEq V] in
theorem Slice.distance (S : Slice I a R l r x u v w y fs hs ts gs) (room : l ≤ r) : I.d u v ≤ 2*(r-l+6*R) := by
  have h := ordered_pair (Rat.le_of_lt S.pos) (limited_infix S.lim S.inside)
    (starts_before (Band.last_mem S.stop.left))
  have := S.beginAt
  have := S.finishAt
  have := S.pos
  unfold InOrderAt at h
  grind

omit [DecidableEq V] in
theorem Slice.low (S : Slice I a R l r x u v w y fs hs ts gs) (m : z ∈ chain u hs) : I.d a z ≤ r+6*R := by
  by_cases eq : z = v
  · rw [eq]; exact S.finishAt
  have := S.stop.before z m eq
  have := S.pos
  grind

omit [DecidableEq V] in
theorem Slice.high (S : Slice I a R l r x u v w y fs hs ts gs) (ne : gs ≠ []) (m : z ∈ chain w gs) : r+11*R ≤ I.d a z := by
  have k := S.next.stop.resolve_right ne
  have t := Strip.right_bound (Rat.le_of_lt S.pos) (limited_infix S.lim S.tail) m
  grind

omit [DecidableEq V] in
theorem Slice.apart {b₀ : V} (S : Slice I a R l r x u v w y fs hs ts gs) (gp : 8*g < 5*R) (ne : gs ≠ []) (h : z ∈ chain u hs)
    (k : b₀ ∈ chain w gs) : 8*g < I.d z b₀ := by
  have := S.low h
  have := S.high ne k
  have := I.triangle a z b₀
  grind

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
