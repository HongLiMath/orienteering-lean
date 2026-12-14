import Orienteering.BandAxisSliceCluster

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


theorem dense_strip (pos : 0 < R) (tr : Trail x y es) (nd : (chain x es).Nodup)
    (lim : Strip.Limited I a R (chain x es)) (sm : Strip.Small I a R (chain x es))
    (cap : Strip.Limited I a B₀ (chain x es)) (gp : 8*g < 5*R)
    (picks : CanPlan c I a g R (200*R+4*widthFor R k) p K fee (chain x es))
    (kp : 0 < k) (count : 2*k+1 ≤ p)
    (busy : ¬ Available I a R β (widthFor R k) (chain x es)) :
    ∃ ps ds, WindowList c I a g R B₀ fee K (chain x es) x y es ps ds ∧
      windows ps = 1 ∧ (k:Rat)*β ≤ Transport.span I (reversals ps) := by
  obtain ⟨b,qs,sel,sz,save,range⟩ := cluster pos k busy
  let l := b-32*R
  let r := b+widthFor R k+32*R
  have enclosed (e : V × V) (m : e ∈ qs) : l ≤ I.d a e.1 ∧ I.d a e.2 + R < r := by
    have t := range e m
    have len := lim e (sel.mem e m) (sel.bad e m)
    have d := I.triangle a e.1 e.2
    unfold l r
    grind
  obtain ⟨e,me⟩ := List.exists_mem_of_ne_nil qs (show qs ≠ [] by rintro rfl; simp at sz; omega)
  have mem := sel.mem e me
  obtain ⟨ll,rr⟩ := enclosed e me
  have low := Strip.right_bound (Rat.le_of_lt pos) lim (Band.ends_mem mem).2

  have sep : l+10*R ≤ r := by
    have := range e me
    unfold l r
    grind
  obtain ⟨u,v,w,fs,hs,ts,gs,rfl,S⟩ := select_slice pos tr nd lim sm mem ll rr
  have le : I.d u v ≤ 200*R+4*widthFor R k := by
    have h := S.distance (by grind)
    unfold l r at h
    grind
  obtain ⟨plan,one,bill⟩ := picks u v hs qs S.stop.left S.nonempty S.inside le
    (S.selection sel enclosed) (by rw [sz]; exact count)
  have join := S.join_list gp one bill (fun _ => quiet_at cap _ _) (quiet_at cap _ _)
    sep (by grind) (empty_list S.next.right ..)
  obtain ⟨_,num,rev,_⟩ := prepend_data x u v w fs ts plan qs (putGap w y gs [])
  obtain ⟨_,z,_,re,_⟩ := put_eq w y gs []
  refine ⟨_,_,join,?_,?_⟩
  · rw [num,z]; rfl
  rw [rev,re,reversals,List.append_nil]
  exact save

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
