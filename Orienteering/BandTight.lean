import Orienteering.BandCritical
import Orienteering.BandTrial

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r : Rat} {q E extra : Nat}
    {sc : Scales (extra+3) (variationFactor q) E}

omit [DecidableEq V] in
theorem locate (pos : 0 < R) (nn : 0 ≤ t) (sm : 5*t ≤ R)
    (lim : Strip.Limited I a R (route x y xs)) (jumps : Strip.Small I a R (route x y xs))
    (radius : ∀ z ∈ route x y xs, ∀ w ∈ route x y xs, I.d z w ≤ envelope I t)
    (lo : Quiet I a t (8*R) l (route x y xs)) (hi : Quiet I a t (8*R) r (route x y xs))
    (start : I.d a x+t < l) (stop : r+t < I.d a y)
    (sel : Selection I a R (route x y xs) qs)
    (range : ∀ e ∈ qs, l+R ≤ I.d a e.1 ∧ I.d a e.1+R ≤ r)
    (large : ∃ e ∈ qs, t < I.d e.1 e.2) :
    ∃ u v ys, Interior I a x y u v R t xs ys ∧ Selection I a R (route u v ys) qs := by
  obtain ⟨e,m,big⟩ := large
  obtain ⟨u,v,ys,pre,post,eq,b,s⟩ := isolate (Rat.le_of_lt pos) lim sel
    (List.length_pos_of_mem m) (by grind : R < 8*R) lo hi range
  have lr := range e m
  obtain ⟨first,last⟩ := Strip.endpoints (Strip.route_ends x y xs)
  rw [eq] at first last
  have preX : x ∈ pre := by
    rcases List.mem_append.mp first with f|f
    · rcases List.mem_append.mp f with f|f
      · exact f
      have := b.start
      have cost := b.first x f (by grind)
      have := I.triangle a x u
      rw [I.symm u x] at cost
      grind
    have := b.after _ f
    grind
  have postY : y ∈ post := by
    rcases List.mem_append.mp last with g|g
    · rcases List.mem_append.mp g with g|g
      · have := b.before _ g; grind
      have := b.finish
      have cost := b.last y g (by grind)
      have := I.triangle a v y
      rw [I.symm y v] at cost
      grind
    exact g
  exact ⟨u,v,ys,interior pos nn sm lim jumps radius eq preX postY b lo hi
    ⟨e,s.mem _ m,s.bad _ m,big⟩,s⟩

/-- If the actual installed generator fails on a comparison, every
selection between two internal quiet cuts has a numerical obstruction. -/
theorem deficit_critical (fail : Deficit sc I a R x y xs) (pos : 0 < R)
    (nd : (route x y xs).Nodup) (lim : Strip.Limited I a R (route x y xs))
    (jumps : Strip.Small I a R (route x y xs))
    (lo : Quiet I a (beta R) (8*R) l (route x y xs))
    (hi : Quiet I a (beta R) (8*R) r (route x y xs))
    (start : I.d a x+beta R < l) (stop : r+beta R < I.d a y)
    (sel : Selection I a R (route x y xs) qs)
    (count : qs.length ≤ extra/2+1)
    (range : ∀ e ∈ qs, l+R ≤ I.d a e.1 ∧ I.d a e.1+R ≤ r)
    (large : ∃ e ∈ qs, beta R < I.d e.1 e.2) :
    ∃ u v ys, Interior I a x y u v R (beta R) xs ys ∧ Selection I a R (route u v ys) qs ∧
      let J := common I (I.d a) x [u,v] (beta R) (beta_small pos).1
      let ds := requests u v qs
      let B := mark x y u v ds
      let Z := channel I (I.d a) u v (beta R) B
      let m := ticks I.vertices.length
      Critical I a R x y xs J B Z ds u v ys (Transport.span I qs) (beta R) (m+1) m := by
  obtain ⟨nn,sm⟩ := beta_small pos
  obtain ⟨u,v,ys,d,s⟩ := locate pos nn sm lim jumps
    (envelope_bound nd (Rat.le_of_lt pos) jumps lim) lo hi start stop sel range large
  have short := raw_shortfall (I:=I) (a:=a) (x:=x) (y:=y) (xs:=xs) (k:=extra/2+1) pos
    (fun w m => fail.2.2.2 w (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr m)))))))
  exact ⟨u,v,ys,d,s,d.critical nn pos nd lim s count (Nat.succ_pos _) _ short⟩

end Orienteering.Discount.Carve.Band.Boundary
