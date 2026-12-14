import Orienteering.BandCrop

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks Transport
variable [DecidableEq V] {q E slots : Nat} {B : Rat}
    {s : Scales slots (variationFactor q) E}

def Saving (s : Scales slots (variationFactor q) E) (I : Instance V) (a : V)
    (R : Rat) (k : Nat) (t : Rat) (vs : List V) :=
  ∃ x y xs, List.IsInfix (route x y xs) vs ∧
    ∃ qs ∈ choices I k, requests x y qs ∈ demands I x y k ∧
      Selection I a R (route x y xs) qs ∧ qs.length = k ∧ (k:Rat)*t ≤ span I qs ∧
      ∃ w ∈ s.library I a R x y, reward I x y xs ≤ reward I x y w ∧
        length I x y w + (I.d a y - I.d a x) + span I qs/2 ≤
          2*length I x y xs + 33*Scales.tolerance E R

theorem quiet_or_saving (B : Rat) (ep : 256 ≤ E) (pos : 0 < R) (nn : 0 ≤ H)
    (room : 0 < k) (cap : 2*k+1 ≤ slots)
    (wide : 2*reach R H k ≤ (settingFor q s.fineDepth R).width)
    (nd : vs.Nodup) (lim : Strip.Limited I a R vs)
    (light : AllLight I a R q s.fineDepth vs)
    (sub : List.IsInfix ys vs) (sm : Strip.Small I a R ys) :
    (∃ c, B ≤ c ∧ c ≤ B + reach R H k ∧ Quiet I a t H c ys) ∨
      Saving s I a R k t ys := by
  rcases quiet_or_many (I:=I) (a:=a) (vs:=ys) (t:=t) pos nn B k with
    h|⟨qs,sel,size,big,range⟩
  · exact .inl h
  have le : R ≤ (settingFor q s.fineDepth R).width := by
    have m := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (show 1 ≤ q+1 by omega)) (Rat.le_of_lt pos)
    simpa [settingFor] using m
  have spread : ∀ e ∈ qs, B-H ≤ I.d a e.1 ∧ I.d a e.1 ≤ B-H+(reach R H k-3*R) := by
    intro e m
    have := range e m
    grind
  obtain ⟨x,y,xs,seg,incl,center⟩ := crop (Rat.le_of_lt pos) (sub_limit lim sub) sel
    (by omega) spread (by grind : 2*(reach R H k-3*R+3*R) ≤ (settingFor q s.fineDepth R).width) le
  obtain ⟨w,mem,re,pr⟩ := s.many_window ep pos nd lim light (seg.trans sub) (small_segment sm seg)
    center incl (by omega) Rat.le_refl
  have low := sum_lower big
  rw [size] at low
  obtain ⟨m,g⟩ := listed I x y (Nat.le_of_eq size)
  exact .inr ⟨x,y,xs,seg,qs,m,g,incl,size,low,w,mem,re,by grind⟩

end Orienteering.Discount.Carve.Band
