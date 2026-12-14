import Orienteering.BandAxisSliceStart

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

variable {N : Nat}


theorem advance (start : Start I a R β γ δ vs x y es u v w fs hs ts gs l r)
    (sub : List.IsInfix (chain x es) vs) (gp : 8*g < 5*R) (small : β ≤ γ)
    (picks : CanPlan c I a g R (200*R+4*δ) p K fee vs) (enough : 3 ≤ p)
    (tail : Scan c I a g R β γ fee K N vs w y gs ps ds) :
    ∃ ps' ds', Scan c I a g R β γ fee K (N+1) vs x y es ps' ds' := by
  obtain ⟨rfl,S,left,right,pre,far,beginning,spread,hit⟩ := start
  obtain ⟨e,choice,prize,maximal⟩ := pick_longest hit R
  obtain ⟨h,fixed,price⟩ := picks u v hs [e] S.stop.left S.nonempty
    (S.inside.trans sub) spread choice enough
  have val := S.join_list gp fixed price (fun _ => left) right far beginning tail.toWindowList
  obtain ⟨_,cnt,gain,_⟩ := prepend_data x u v w fs ts h [e] ps
  refine ⟨_,_,val,?_,?_,?_⟩
  · rw [cnt]; exact Nat.succ_le_succ tail.count
  · rw [cnt,Rat.natCast_add,gain,span_add]
    have := tail.gain
    grind
  rw [cnt,gain]
  exact tail.finish.imp (fun k => by rw [k])
    (S.stored small pre (right.sub sub) maximal)

/-- Find all windows in a bounded number of steps of the analysis.
The network includes every admissible choice of the bounded data. -/
theorem scan_strip (avail : Available I a R β δ vs)
    (pos : 0 < R) (nd : vs.Nodup) (lim : Strip.Limited I a R vs)
    (sm : Strip.Small I a R vs) (gp : 8*g < 5*R) (small : β ≤ γ)
    (picks : CanPlan c I a g R (200*R+4*δ) p K fee vs) (enough : 3 ≤ p)
    (tr : Trail x y es) (sub : List.IsInfix (chain x es) vs) (N : Nat) :
    ∃ ps ds, Scan c I a g R β γ fee K N vs x y es ps ds := by
  induction N generalizing x es with
  | zero => exact ⟨_,_,no_pick tr (.inl rfl)⟩
  | succ N ih =>
    by_cases empty : significant I a γ (chain x es) = []
    · exact ⟨_,_,no_pick tr (.inr empty)⟩
    obtain ⟨u,v,w,fs,hs,ts,gs,l,r,head⟩ := first_window avail pos tr
      (nd.sublist sub.sublist) (limited_infix lim sub) (small_infix sm sub) empty
    have next : List.IsInfix (chain w gs) vs := head.slice.tail.trans (by rw [← head.split]; exact sub)
    obtain ⟨ps,ds,tail⟩ := ih head.slice.next.right next
    exact advance head sub gp small picks enough tail

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
