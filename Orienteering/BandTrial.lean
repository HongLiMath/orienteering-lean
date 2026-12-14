import Orienteering.BandExpanded

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks Growth.Completion.Restricted.Series.Loops Transport
variable [DecidableEq V] {q E slots : Nat} {B W : Rat}
    {s : Scales slots (variationFactor q) E}
variable {bs : List (Row V)} {ps : List (List V)} {i j : V} {b : Row V}
variable {extra : Nat}

def trial (s : Scales (extra+3) (variationFactor q) E) (I : Instance V) (a : V)
    (R : Rat) (x y : V) :=
  s.library I a R x y ++ routes s I a R (extra/2+1) ++
    Boundary.Whole.Expanded.schedule I a R x y (extra/2+1)

def Success (s : Scales (extra+3) (variationFactor q) E) (I : Instance V)
    (a : V) (R : Rat) (x y : V) (xs : List V) :=
  ∃ w ∈ trial s I a R x y, Affordable I a R x y xs w ∧ reward I x y xs ≤ reward I x y w

theorem inside_success (s : Scales (extra+3) (variationFactor q) E)
    (ep : 16777216 ≤ E) (pos : 0 < R) (nd : vs.Nodup) (lim : Strip.Limited I a R vs)
    (light : AllLight I a R q s.fineDepth vs)
    (sub : List.IsInfix (route x y xs) vs) (sm : Strip.Small I a R (route x y xs))
    (big : ¬ Strip.Limited I a (Scales.outside R) (route x y xs))
    (center : ∀ z ∈ route x y xs, I.d x z ≤ (settingFor q s.fineDepth R).width) :
    Success s I a R x y xs := by
  obtain ⟨qs,_,p,cap,large,keep⟩ := Scales.window_pairs pos big extra
  obtain ⟨w,m,re,le⟩ := s.many_window (by omega) pos nd lim light sub sm center
    p.toSelection cap Rat.le_refl
  have half : span I qs/2*2 = span I qs := Rat.div_mul_cancel (by decide)
  have base : R/2*2 = R := Rat.div_mul_cancel (by decide)
  have mid : Scales.outside R/2*2 = Scales.outside R := Rat.div_mul_cancel (by decide)
  have price := Scales.toll_small ep pos
  exact ⟨w,List.mem_append.mpr (.inl (List.mem_append.mpr (.inl m))),⟨by grind,fun hit => by have := keep hit; grind⟩,re⟩

def Deficit (s : Scales (extra+3) (variationFactor q) E) (I : Instance V)
    (a : V) (R : Rat) (x y : V) (xs : List V) :=
  (∃ z ∈ route x y xs, (settingFor q s.fineDepth R).width < I.d x z) ∧
  Arrangement s I a R (extra/2+1) (route x y xs) ∧
  (∃ w ∈ trial s I a R x y, Affordable I a R x y xs w) ∧
  ∀ w ∈ trial s I a R x y, Affordable I a R x y xs w → reward I x y w < reward I x y xs

theorem success_or_deficit (s : Scales (extra+3) (variationFactor q) E)
    (ep : 16777216 ≤ E) (count : 536870912 ≤ extra/2+1) (size : widthFor (extra/2+1) ≤ q)
    (pos : 0 < R) (nd : vs.Nodup) (lim : Strip.Limited I a R vs)
    (light : AllLight I a R q s.fineDepth vs)
    (sub : List.IsInfix (route x y xs) vs) (sm : Strip.Small I a R (route x y xs))
    (big : ¬ Strip.Limited I a (Scales.outside R) (route x y xs)) :
    Success s I a R x y xs ∨ Deficit s I a R x y xs := by
  by_cases yes : Success s I a R x y xs
  · exact .inl yes
  have arr := arrange s ep count size pos nd lim light sub sm big
  obtain ⟨w,m,price,_⟩ := arr.affordable pos ep (nd.sublist sub.sublist) (sub_limit lim sub)
  refine .inr ⟨?_,arr,⟨_,List.mem_append.mpr (.inl (List.mem_append.mpr (.inr m))),price⟩,?_⟩
  · apply Classical.byContradiction
    intro small
    exact yes (inside_success s ep pos nd lim light sub sm big
      (fun z h => Rat.not_lt.mp fun l => small ⟨z,h,l⟩))
  intro z mz le
  exact Rat.not_le.mp (fun re => yes ⟨z,mz,le,re⟩)

end Orienteering.Discount.Carve.Band
