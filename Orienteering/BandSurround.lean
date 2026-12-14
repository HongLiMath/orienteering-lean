import Orienteering.BandCore

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks Transport
variable [DecidableEq V] {q E slots : Nat} {B W : Rat}
    {s : Scales slots (variationFactor q) E}

def Surrounded (s : Scales slots (variationFactor q) E) (I : Instance V)
    (a : V) (R t H : Rat) (k : Nat) (ys : List V) (qs : List (V × V)) (B W : Rat) :=
  ∃ l r x y xs pre post, ys = pre ++ route x y xs ++ post ∧
    Quiet I a t H l ys ∧ Quiet I a t H r ys ∧
    B-R-reach R H k ≤ l ∧ r ≤ B+W+R+reach R H k ∧
    Border I a t l r x y xs pre post ∧ Selection I a R (route x y xs) qs ∧
    (∀ z ∈ route x y xs, I.d x z ≤ (settingFor q s.fineDepth R).width) ∧
    requests x y qs ∈ demands I x y k ∧
    ∃ w ∈ s.library I a R x y, reward I x y xs ≤ reward I x y w ∧
      length I x y w + (I.d a y - I.d a x) + span I qs/2 ≤
        2*length I x y xs + 33*Scales.tolerance E R

/-- A second threshold t is used for the boundaries. It need not be
the threshold at which the input pairs were selected. -/
theorem surround (ep : 256 ≤ E) (pos : 0 < R) (room : R < H)
    (cap : 2*k+1 ≤ slots)
    (wide : 2*(W+3*R+2*reach R H k) ≤ (settingFor q s.fineDepth R).width)
    (nd : vs.Nodup) (lim : Strip.Limited I a R vs)
    (light : AllLight I a R q s.fineDepth vs)
    (sub : List.IsInfix ys vs) (sm : Strip.Small I a R ys)
    (sel : Selection I a R ys qs) (ne : 0 < qs.length) (size : qs.length ≤ k)
    (range : ∀ e ∈ qs, B ≤ I.d a e.1 ∧ I.d a e.1 ≤ B+W) :
    Saving s I a R k t ys ∨ Surrounded s I a R t H k ys qs B W := by
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil qs (List.ne_nil_of_length_pos ne)
  have bw := range e he
  have nn : 0 ≤ H := by grind
  have reachpos : 0 ≤ reach R H k := Rat.mul_nonneg Rat.natCast_nonneg (by grind)
  have bound : 2*reach R H k ≤ (settingFor q s.fineDepth R).width := by grind
  have quiet := fun D => quiet_or_saving (t:=t) D ep pos nn (by omega : 0 < k)
    cap bound nd lim light sub sm
  rcases quiet (B-R-reach R H k) with ⟨l,ll,lh,cl⟩|done
  · rcases quiet (B+W+R) with ⟨r,rl,rh,cr⟩|done
    · have inside : ∀ e ∈ qs, l+R ≤ I.d a e.1 ∧ I.d a e.1+R ≤ r := by
        intro f mf
        have := range f mf
        grind
      obtain ⟨x,y,xs,pre,post,eq,h,sel'⟩ :=
        isolate (Rat.le_of_lt pos) (sub_limit lim sub) sel ne room cl cr inside
      have seg : List.IsInfix (route x y xs) ys := ⟨pre,post,eq.symm⟩
      have center := central h (Rat.le_of_lt pos) (sub_limit (sub_limit lim sub) seg)
        (by grind : 2*(r-l+R) ≤ (settingFor q s.fineDepth R).width) (by grind)
      obtain ⟨w,m,re,pr⟩ := s.many_window ep pos nd lim light (seg.trans sub) (small_segment sm seg)
        center sel' (by omega) Rat.le_refl
      exact .inr ⟨l,r,x,y,xs,pre,post,eq,cl,cr,ll,rh,h,sel',center,(listed I x y size).2,
        w,m,re,by grind⟩
    exact .inl done
  exact .inl done

end Orienteering.Discount.Carve.Band
