import Orienteering.BandAxisStripData

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {e : V × V} {q : V → Rat}

variable {P Q : V → Bool} {base : Book V} {ps : List (Part V)}

open Carve.Band.Boundary.Whole.Sweep.Metered Poly

variable {lo hi : Strip.State V} {l r : List V} {φ : V → Bool} {γ : Rat}

variable {D' : List V} {lefts rights : List V} {o : V}

variable {k k' : Nat} {bs ds : Pairs V}

open Carve
variable {fs gs ts hs : Pairs V} {plan₁ : Carve.Plan V}
  {ps₁ ps₂ : List (Part V)} {X Y : V} {i₁ i₂ : Nat}

variable {ds₁ ds₂ : Pairs V} {n₁ n₂ : Nat}


theorem Halves.subsegments
    (h : Halves c I a g x u v y fs gs ps n ps₁ ps₂ ds₁ ds₂ n₁ n₂)
    (s : Segment c I a g β R k k' x y es ps ds n)
    (join : chain x es = chain x fs ++ chain v gs) (α : Rat) (nn : 0 ≤ β) :
    Segment c I a g β R k k' x u fs ps₁ ds₁ n₁ ∧
    Segment c I a g β R k k' v y gs ps₂ ds₂ n₂ ∧
    markers x u ps₁ ⊆ markers x y ps ∧ markers v y ps₂ ⊆ markers x y ps ∧
    guaranteed I x y β α ps (chain x es).length ≤
      guaranteed I x u β α ps₁ (chain x fs).length +
      guaranteed I v y β α ps₂ (chain v gs).length := by
  have nd := s.once
  rw [join] at nd
  have dis := (List.nodup_append.mp nd).2.2
  have nx (m : x ∈ chain v gs) := dis x (.head _) x m rfl
  have ny (m : y ∈ chain x fs) := dis y m y (Carve.Band.last_mem h.right.path.1) rfl
  have keep := h.keep _ _ nx ny
  have l := (List.sublist_append_left _ _).trans keep
  have r := (List.sublist_append_right _ _).trans keep
  have cost (ls : Pairs V) : 0 ≤ total (metric I) ls := total_nonneg _ (fun _ _ => I.nonneg _ _)
  have mass := h.mass
  refine ⟨s.inherit h.left (by rw [join]; exact List.infix_append_left) l
    (by omega) h.size.1 ?_,s.inherit h.right (by rw [join]; exact List.infix_append_right)
    r (by omega) h.size.2 ?_,l.subset,r.subset,?_⟩
  · rw [← h.joins,total_append]
    have := cost (links ps₂)
    grind
  · rw [← h.joins,total_append]
    have := cost (links ps₁)
    grind
  rw [join,List.length_append]
  exact h.credit nn α nx ny _ _

omit [DecidableEq V] in
theorem step_free (sm : Strip.Small I a R ((l++[u])++v::r)) :
    Orienteering.Grid.fee I a R u v = 0 := by
  have sub : List.IsInfix [u,v] ((l++[u])++v::r) := ⟨l,r,by simp⟩
  have le := (small_infix sm sub).1
  rw [Orienteering.Grid.fee,if_neg (by grind)]

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
