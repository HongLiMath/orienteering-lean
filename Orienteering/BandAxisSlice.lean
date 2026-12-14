import Orienteering.BandAxisSamples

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

/- Drop the prefix and suffix outside the set. The remaining walk
can leave the set arbitrarily many times. -/
omit [DecidableEq V] in
theorem trim_left (p : V → Prop) (vs : List V) (h : ∃ u ∈ vs, p u) :
    ∃ pre x xs, vs = pre ++ x::xs ∧ (∀ v ∈ pre, ¬p v) ∧ p x := by
  induction vs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases ok : p x
    · exact ⟨[],x,xs,rfl,by simp,ok⟩
    obtain ⟨u,m,hu⟩ := h
    obtain ⟨pre,y,ys,rfl,far,py⟩ := ih ⟨u,(List.mem_cons.mp m).resolve_left
      (by intro e; exact ok (e ▸ hu)),hu⟩
    exact ⟨x::pre,y,ys,rfl,List.forall_mem_cons.mpr ⟨ok,far⟩,py⟩

omit [DecidableEq V] in
theorem trim_both (p : V → Prop) (vs : List V) (h : ∃ u ∈ vs, p u) :
    ∃ pre x xs post, vs = pre ++ (x::xs) ++ post ∧ (∀ v ∈ pre, ¬p v) ∧
      (∀ v ∈ post, ¬p v) ∧ p x ∧
      (xs = [] ∨ ∃ ys y, xs = ys ++ [y] ∧ p y) := by
  obtain ⟨pre,x,xs,rfl,left,px⟩ := trim_left p vs h
  by_cases later : ∃ u ∈ xs, p u
  · obtain ⟨v,mem,ok⟩ := later
    obtain ⟨s,y,ys,eq,far,py⟩ := trim_left p xs.reverse ⟨v,List.mem_reverse.mpr mem,ok⟩
    have e := congrArg List.reverse eq
    simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons] at e
    exact ⟨pre,x,ys.reverse ++ [y],s.reverse,by simp [e],
      left,fun v m => far v (List.mem_reverse.mp m),px,.inr ⟨_,_,rfl,py⟩⟩
  exact ⟨pre,x,[],xs,by simp,left,fun v m pv => later ⟨_,m,pv⟩,px,.inl rfl⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
