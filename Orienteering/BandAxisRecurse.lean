import Orienteering.BandAxisDecision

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


/-- Every cut furnished by the multiplier search can be used immediately.
There is no terminal assumption on either child. -/
theorem Segment.assemble (scale : Scales c g β ρ γ R)
    (s : Segment c I a g β R k k' x y es ps ds n)
    (lim : Exterior I a γ (chain x es) ds) (sz : (chain x es).length ≤ m)
    (ad : PlacedAt I a b (build c I a b g β ρ scale.nn) β ρ
      (markers x y ps) i j lo hi x y (chain x es))
    (free : Orienteering.Grid.fee I a R y ((build c I a b g β ρ scale.nn).node I a b j) = 0) :
    let α := (c.C:Rat)*g
    let vs := chain x es
    Portion I a b (build c I a b g β ρ scale.nn) R (24*ρ+27*α) i j vs
      (guaranteed I x y β α ps vs.length) vs.length := by
  induction m generalizing x y es ps ds n i j lo hi with
  | zero => simp [Carve.chain] at sz
  | succ m ih =>
    rcases s.decide scale lim ad free with cut|ok
    · obtain ⟨l,u,v,r,p,φ,eq,_,right,safe,first,last⟩ := cut
      obtain ⟨fs,gs,ps₁,ps₂,ds₁,ds₂,n₁,n₂,le,re,h,stored⟩ :=
        s.seq.cut eq safe (right v (.head _))
      have join : chain x es = chain x fs ++ chain v gs := by rw [le,re,eq]
      obtain ⟨ls,rs,lk,rk,pay⟩ := h.subsegments s join ((c.C:Rat)*g) scale.nn
      have sm := s.small
      rw [eq] at sm
      have fee : Orienteering.Grid.fee I a R u
          ((build c I a b g β ρ scale.nn).node I a b p) = 0 := by
        rw [last.assigned.start]
        exact step_free sm
      rw [← le] at first
      rw [← re] at last
      have left_sz : (chain x fs).length ≤ m := by rw [eq] at sz; rw [le]; simp at sz ⊢; omega
      have right_sz : (chain v gs).length ≤ m := by rw [eq] at sz; rw [re]; simp at sz ⊢; omega
      have nd := s.once
      rw [join] at lim nd
      obtain ⟨lh,rh⟩ := lim.divide nd h.left h.right stored
      have left := ih ls lh left_sz (first.shrink lk) fee
      have other := ih rs rh right_sz (last.shrink rk) free
      have both := Portion.concat left other nd
      dsimp only
      rw [join]
      rw [join] at pay
      exact ⟨both.1,both.2.weaken pay (by rw [List.length_append]; exact Nat.le_refl _)⟩
    exact ok

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
