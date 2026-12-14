import Orienteering.BandAxisSliceMarkers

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


omit [DecidableEq V] in
theorem on_suffix (nd : (xs++ys).Nodup)
    (mz : z ∈ ys) (p : Precedes (xs++ys) z A) :
    Precedes ys z A := by
  rcases p with eq|mem
  · exact .inl eq
  have no (h : z ∈ xs) : False := (List.nodup_append.mp nd).2.2 _ h _ mz rfl
  rcases (Strip.pairs_join ..).mp mem with h|h|h
  · exact (no (Band.ends_mem h).1).elim
  · exact .inr h
  exact (no h.1).elim

omit [DecidableEq V] in
theorem Slice.order_tail (S : Slice I a R l r x u v w y fs hs ts gs) (mz : z ∈ chain w gs) 
    (p : Precedes (chain x (fs++(hs++(ts++gs)))) z A) :
    Precedes (chain w gs) z A := by
  have tr := (S.start.left.append S.stop.left).append S.next.left
  obtain ⟨pre,_,eq,_⟩ := split_chain tr gs
  have nd := S.nd
  simp only [List.append_assoc] at eq
  rw [eq] at nd p
  exact on_suffix nd mz p

structure Ranked (I : Instance V) (a x y : V) (ps : List (Part V)) (es : Pairs V) : Prop where
  floor : ∀ z ∈ markers x y ps, I.d a x ≤ I.d a z
  order : InSequence I a (markers x y ps) (chain x es)

theorem Slice.tail_sorted (S : Slice I a R l r x u v w y fs hs ts gs) (tail : Sequence c I a g w y gs ps ds n)
    (rank : Ranked I a w y ps gs) :
    InSequence I a (w::markers w y ps) (chain x (fs++(hs++(ts++gs)))) := by
  have m (b : V) (mem : b ∈ w::markers w y ps) : b ∈ chain w gs := by
    rcases List.mem_cons.mp mem with rfl|k
    · exact .head _
    exact tail.inside k
  intro z mz t mt p
  have q := S.order_tail (m _ mz) p
  rcases List.mem_cons.mp mt with rfl|t₁
  · rw [no_earlier (S.nd.sublist S.tail.sublist) ⟨_,rfl⟩ q]
    exact Rat.le_refl
  rcases List.mem_cons.mp mz with rfl|k
  · exact rank.floor _ t₁
  exact rank.order _ k _ t₁ q

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
