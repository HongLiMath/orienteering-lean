import Orienteering.BandAxisRight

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

variable {z₀ : Node V n}

omit [DecidableEq V] in
theorem enclose (pos : 0 ≤ R) (fine : steps_le I R vs)
    (mem : z₀ ∈ refined n vs) (nn : 0 ≤ W) :
    let J := subdivide I n
    ∃ x xs, List.IsInfix (x::xs) vs ∧ refined n (x::xs) ⊆ refined n vs ∧
      (∀ r ∈ refined n vs, J.d z₀ r ≤ W → r ∈ refined n (x::xs)) ∧
      J.d z₀ (.inl x) ≤ W+R ∧
      (xs = [] ∨ ∃ ys y, xs = ys ++ [y] ∧ J.d z₀ (.inl y) ≤ W+R) := by
  intro J
  have some : ∃ v ∈ vs, J.d z₀ (.inl v) ≤ W+R := by
    apply Classical.byContradiction
    intro no
    have empty := trim_prefix (pre := vs) (xs := []) (z₀ := z₀) (W := W) pos
      (by rw [List.append_nil]; exact fine) (fun z m h => no ⟨z,m,h⟩)
    rw [List.append_nil] at empty
    exact List.not_mem_nil (empty.2.2 _ mem (by rw [J.diag]; exact nn))
  obtain ⟨pre,x,xs,post,rfl,l,r,hx,last⟩ := trim_both _ vs some
  have eq : pre ++ x::xs ++ post = pre ++ x::(xs ++ post) := by simp
  rw [eq] at fine ⊢
  obtain ⟨st,sub,keep⟩ := trim_prefix (z₀ := z₀) (W := W) pos fine l
  obtain ⟨sub',keep'⟩ := trim_suffix (z₀ := z₀) (W := W) pos st r
  exact ⟨x,xs,⟨pre,post,eq⟩,List.Subset.trans sub' sub,
    fun r m d => keep' r (keep r m d) d,hx,last⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
