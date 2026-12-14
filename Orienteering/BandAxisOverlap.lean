import Orienteering.BandAxisWhole

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Series.Landmarks
variable {R W : Rat} {q k h : Nat} {xs ys pre post : List V} {u : V} {p : V → Prop}
  {r : Node V n} {z₀ : Node V n} {ds : List (Node V n)}


omit [DecidableEq V] in
theorem in_core (nd : vs.Nodup) (big : List.IsInfix ys vs)
    (sub : (x::xs).Sublist vs) (first : x ∈ ys)
    (last : ∃ v ∈ ys, Strip.ends v (x::xs)) : (x::xs).Sublist ys := by
  obtain ⟨l,r,rfl⟩ := big
  obtain ⟨u,mu,s,eq⟩ := last
  obtain ⟨left,right,split,prev,next⟩ := List.sublist_append_iff.mp sub
  obtain ⟨nd',_,dis⟩ := List.nodup_append.mp nd
  have empty : right = [] := by
    cases right with
    | nil => rfl
    | cons z zs =>
      have m : u ∈ z::zs := by
        have a : (left ++ z::zs).getLast? = some u := by rw [← split,eq]; simp
        exact List.mem_of_getLast? (show (z::zs).getLast? = some u from by simpa using a)
      exact False.elim (dis u (List.mem_append.mpr (.inr mu)) u (next.subset m) rfl)
  rw [empty,List.append_nil] at split
  rw [← split] at prev
  obtain ⟨s,t,eq',s₀,t₀⟩ := List.sublist_append_iff.mp prev
  cases s with
  | nil => simpa [eq'] using t₀
  | cons w ws =>
    simp only [List.cons_append,List.cons.injEq] at eq'
    rw [← eq'.1] at s₀
    exact False.elim ((List.nodup_append.mp nd').2.2 x (s₀.subset (.head _)) x first rfl)

omit [DecidableEq V] in
theorem fine_infix (h : Cuts.Fine I t x xs)
    (part : List.IsInfix (y::ys) (x::xs)) : Cuts.Fine I t y ys := by
  obtain ⟨l,r,e⟩ := part
  rw [List.append_assoc] at e
  have f : Cuts.Fine I t y (ys++r) := by
    induction l generalizing x xs with
    | nil => simp only [List.nil_append,List.cons_append,List.cons.injEq] at e; grind
    | cons z l ih =>
      simp only [List.cons_append,List.cons.injEq] at e
      cases xs with
      | nil => have := congrArg List.length e.2; simp at this
      | cons w ws => exact ih h.2 e.2
  clear e h
  induction ys generalizing y with
  | nil => trivial
  | cons u us ih => exact ⟨f.1,ih f.2⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
