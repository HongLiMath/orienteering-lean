import Orienteering.BandAxisSliceContact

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

variable {fee : Rat} {o : List V}


/-- The reference list vs stays fixed as the recursion passes to a
suffix. Thus each new marker will be usable in the whole strip. -/
structure WindowList (c : Parameters) (I : Instance V) [DecidableEq V] (a : V)
    (g R β fee : Rat) (K : Nat) (vs : List V) (x y : V)
    (es : Pairs V) (ps : List (Part V)) (ds : Pairs V) : Prop where
  seq : Sequence c I a g x y es ps ds (windows ps * K)
  rank : Ranked I a x y ps es
  clean : ∀ z ∈ markers x y ps, Interior I a R β vs z
  size : ps.length ≤ 3*windows ps+1
  bill : total (metric I) (links ps) ≤ (windows ps:Rat)*fee

theorem empty_list (tr : Trail x y es) (c : Parameters) (I : Instance V)
    (a : V) (g R β fee : Rat) (K : Nat) (vs : List V) :
    WindowList c I a g R β fee K vs x y es (putGap x y es []) [] := by
  have s := Sequence.put (c := c) (I := I) (a := a) (g := g) (.done y) tr
  rw [List.append_nil] at s
  have w : windows (putGap x y es []) = 0 := (put_eq x y es []).2.1
  have marks : markers x y (putGap x y es []) = [] := by
    cases es <;> simp [markers,putGap,gaps,Search.ends]
  refine ⟨by rw [w,Nat.zero_mul]; exact s,⟨by simp [marks],by simp [InSequence,marks]⟩,
    by simp [marks],?_,?_⟩
  · rw [w]; exact (put_eq x y es []).1
  rw [(put_eq x y es []).2.2.2.2,w,links,total]
  grind

theorem Slice.join_list (S : Slice I a R l r x u v w y fs hs ts gs) (gp : 8*g < 5*R)
    (head : OneWindow c I a g u v qs hs plan₀ K)
    (bill : total (metric I) plan₀.links ≤ fee)
    (left : fs ≠ [] → Quiet I a β (32*R) l vs)
    (right : Quiet I a β (32*R) r vs)
    (sep : l+10*R ≤ r) (beginning : I.d a x ≤ r)
    (tail : WindowList c I a g R β fee K vs w y gs ps ds) :
    WindowList c I a g R β fee K vs x y (fs++(hs++(ts++gs)))
      (Blocks.prepend x u v w fs ts plan₀ qs ps) (hs++ds) := by
  obtain ⟨size,count,_,link⟩ := prepend_data x u v w fs ts plan₀ qs ps
  refine ⟨?_,S.ranked tail.seq tail.rank sep beginning _ _,
    S.interior tail.seq tail.clean left right _ _,?_,?_⟩
  · rw [count,Nat.succ_mul,Nat.add_comm]
    exact S.prepend gp head tail.seq
  · have := tail.size; omega
  rw [link,total_append,count,Rat.natCast_add]
  have := tail.bill
  grind

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
