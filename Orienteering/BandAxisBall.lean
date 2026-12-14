import Orienteering.BandAxisRefined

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


/- Trim a child interval at its first and last visits to the ball.
Its new endpoints may both be subdivision vertices. -/
omit [DecidableEq V] in
theorem trim_ball (nd : vs.Nodup) (part : List.IsInfix us vs)
    (big : List.IsInfix ys vs) (mem : z ∈ us) (nn : 0 ≤ W)
    (closed : ∀ r ∈ vs, I.d z r ≤ W → r ∈ ys) :
    ∃ x xs, List.IsInfix (x::xs) us ∧ (x::xs).Sublist ys ∧
      ∀ r ∈ us, I.d z r ≤ W → r ∈ x::xs := by
  obtain ⟨l,x,xs,r,eq,left,right,near,last⟩ :=
    trim_both (fun u => I.d z u ≤ W) us ⟨z,mem,by change I.d z z ≤ W; rw [I.diag]; exact nn⟩
  have localPart : List.IsInfix (x::xs) us := ⟨l,r,eq.symm⟩
  have small := localPart.trans part
  have start := closed _ (small.subset (.head _)) near
  refine ⟨x,xs,localPart,in_core nd big small.sublist start ?_,?_⟩
  · rcases last with rfl|⟨mid,y,rfl,near⟩
    · exact ⟨x,start,[],rfl⟩
    exact ⟨y,closed _ (small.subset (by simp)) near,x::mid,rfl⟩
  intro v m d
  rw [eq] at m
  rcases List.mem_append.mp m with m|m
  · exact (List.mem_append.mp m).resolve_left (fun h => left _ h d)
  exact False.elim (right _ m d)

omit [DecidableEq V] in
theorem sampled_cost (light : AllLight I a R q h vs)
    (seg : List.IsInfix (route x y xs) vs) (sm : Strip.Small I a R (route x y xs))
    (center : ∀ z ∈ route x y xs, I.d x z ≤ (settingFor q h R).width)
    (order : ds.Sublist (refined n (route x y xs)))
    (sz : ds.length ≤ sampleQuota h) :
    Strip.along (subdivide I n).d ds < threshold q R := by
  let J := subdivide I n
  rcases List.sublist_cons_iff.mp order with m|⟨ds',rfl,m⟩
  · have upper := light.subdivision seg sm center m sz
    have le : Strip.along J.d ds ≤ Strip.along J.d (.inl x :: ds) := by
      cases ds with
      | nil => exact Rat.le_refl
      | cons v ds =>
        have := J.nonneg (.inl x) v
        change _ ≤ J.d (.inl x) v + Strip.along J.d (v::ds)
        grind
    exact Rat.not_le.mp (fun ge => Rat.not_le.mpr upper (Rat.le_trans ge le))
  exact light.subdivision seg sm center m (by rw [List.length_cons] at sz; omega)

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
