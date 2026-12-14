import Orienteering.BandAxisCrossingPairs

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


/-- The protected part consists of hs. The next search starts at w,
after the gap ts. The last two cuts may reach the strip end. -/
structure Slice (I : Instance V) (a : V) (R l r : Rat) (x u v w y : V)
    (fs hs ts gs : Pairs V) : Prop where
  start : Crossing I a R l x u y fs (hs++(ts++gs))
  stop : Crossing I a R r u v y hs (ts++gs)
  next : Crossing I a R (r+12*R) v w y ts gs
  nd : (chain x (fs++(hs++(ts++gs)))).Nodup
  lim : Strip.Limited I a R (chain x (fs++(hs++(ts++gs))))
  pos : 0 < R
  beginAt : l ≤ I.d a u
  finishAt : I.d a v ≤ r+6*R
  nonempty : hs ≠ []

omit [DecidableEq V] in
theorem select_slice (pos : 0 < R) (tr : Trail x y es) (nd : (chain x es).Nodup)
    (lim : Strip.Limited I a R (chain x es)) (sm : Strip.Small I a R (chain x es))
    (m : e ∈ Grid.pairs (chain x es)) (ge : l ≤ I.d a e.1) (lt : I.d a e.2 + R < r) :
    ∃ u v w fs hs ts gs, es = fs++(hs++(ts++gs)) ∧ Slice I a R l r x u v w y fs hs ts gs := by
  obtain ⟨u,fs,ss,rfl,l₁⟩ := seek tr sm l
  have h := last_part l₁.left ss
  have t := small_infix sm h
  have picked := l₁.late nd m ge
  obtain ⟨v,hs,ds,rfl,l₂⟩ := seek l₁.right t r
  have inside := l₂.early (Rat.le_of_lt pos) (limited_infix lim h) picked lt
  have nonempty : hs ≠ [] := by
    rintro rfl
    simp [Carve.chain,Grid.pairs] at inside
  have beginAt : l ≤ I.d a u := l₁.stop.resolve_right (by simp [nonempty])
  have endpoint := (l₂.bound nonempty).2
  obtain ⟨w,ts,gs,rfl,l₃⟩ := seek l₂.right (small_infix t (last_part l₂.left ds)) (r+12*R)
  exact ⟨_,_,_,_,_,_,_,rfl,l₁,l₂,l₃,nd,lim,pos,beginAt,endpoint,nonempty⟩

omit [DecidableEq V] in
theorem Slice.in_window (s₀ : Slice I a R l r x u v w y fs hs ts gs) (m : e ∈ Grid.pairs (chain x (fs++(hs++(ts++gs)))))
    (ge : l ≤ I.d a e.1) (lt : I.d a e.2 + R < r) :
    e ∈ Grid.pairs (chain u hs) :=
  s₀.stop.early (Rat.le_of_lt s₀.pos) (limited_infix s₀.lim (last_part s₀.start.left _))
    (s₀.start.late s₀.nd m ge) lt

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
