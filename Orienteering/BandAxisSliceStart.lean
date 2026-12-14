import Orienteering.BandAxisSliceScan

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


def Available (I : Instance V) (a : V) (R β δ : Rat) (vs : List V) :=
  ∀ b, ∃ l, b ≤ l ∧ l ≤ b+δ ∧ Quiet I a β (32*R) l vs

structure Start (I : Instance V) (a : V) (R β γ δ : Rat) (vs : List V)
    (x y : V) (es : Pairs V) (u v w : V) (fs hs ts gs : Pairs V) (l r : Rat) : Prop where
  split : es = fs++(hs++(ts++gs))
  slice : Slice I a R l r x u v w y fs hs ts gs
  left : Quiet I a β (32*R) l vs
  right : Quiet I a β (32*R) r vs
  pre : ∀ e ∈ significant I a γ (chain x es), l+32*R ≤ I.d a e.1
  far : l+10*R ≤ r
  bound : I.d a x ≤ r
  spread : I.d u v ≤ 200*R+4*δ
  hit : significant I a γ (chain u hs) ≠ []

omit [DecidableEq V] in
theorem first_window (avail : Available I a R β δ vs)
    (pos : 0 < R) (tr : Trail x y es) (nd : (chain x es).Nodup)
    (lim : Strip.Limited I a R (chain x es)) (sm : Strip.Small I a R (chain x es))
    (ne : significant I a γ (chain x es) ≠ []) :
    ∃ u v w fs hs ts gs l r, Start I a R β γ δ vs x y es u v w fs hs ts gs l r := by
  obtain ⟨e,m,first⟩ := least (fun z => I.d a z.1) _ ne
  obtain ⟨mem,bad,long⟩ := significant_iff.mp m
  have d := lim e mem bad
  have h := I.triangle a e.1 e.2
  have early := Strip.right_bound (Rat.le_of_lt pos) lim (Band.ends_mem mem).1
  obtain ⟨l,ll,ul,left⟩ := avail (I.d a e.1 - 32*R - δ)
  obtain ⟨r,lr,ur,right⟩ := avail (I.d a e.1 + 32*R)
  have ge : l ≤ I.d a e.1 := by grind
  have lt : I.d a e.2 + R < r := by grind
  obtain ⟨u,v,w,fs,hs,ts,gs,rfl,S⟩ := select_slice pos tr nd lim sm mem ge lt
  refine ⟨_,_,_,_,_,_,_,_,_,rfl,S,left,right,?_,by grind,by grind,?_,?_⟩
  · intro z mz
    have := first z mz
    grind
  · have := S.distance (by grind)
    grind
  exact List.ne_nil_of_mem (significant_iff.mpr ⟨S.in_window mem ge lt,bad,long⟩)

end Blocks

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
