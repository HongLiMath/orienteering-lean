import Orienteering.BandPartition

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks Growth.Completion.Restricted.Series.Loops Transport
variable [DecidableEq V] {q E slots : Nat} {B W : Rat}
    {s : Scales slots (variationFactor q) E}

def masked (I : Instance V) (a : V) (R H : Rat) (k : Nat) (qs : List (V × V)) :=
  Cuts.muted I (Band.zone I a (margin R H k) qs)

/-- Both the demand list and the mask used for interpolation are
determined by the same list of guessed vertex pairs. -/
def LocalWalk (s : Scales slots (variationFactor q) E) (I : Instance V)
    (a : V) (R H : Rat) (k : Nat) (qs : List (V × V)) (x y : V) (xs w : List V) :=
  let J := masked I a R H k qs
  requests x y qs ∈ demands I x y k ∧ w ∈ s.library J a R x y ∧
  reward I x y xs ≤ reward J x y w ∧
  length I x y w + (I.d a y - I.d a x) + span I qs/2 ≤
    2*length I x y xs + 33*Scales.tolerance E R

theorem interpolate_mask (ep : 256 ≤ E) (pos : 0 < R) (cap : 2*k+1 ≤ slots)
    (nd : vs.Nodup) (lim : Strip.Limited I a R vs)
    (light : AllLight I a R q s.fineDepth vs)
    (seg : List.IsInfix (route x y xs) vs) (sm : Strip.Small I a R (route x y xs))
    (center : ∀ z ∈ route x y xs, I.d x z ≤ (settingFor q s.fineDepth R).width)
    (sel : Selection I a R (route x y xs) qs) (size : qs.length ≤ k)
    (keep : ∀ z ∈ route x y xs, Band.zone I a (margin R H k) qs z = true) :
    ∃ w, LocalWalk s I a R H k qs x y xs w := by
  let mask := Band.zone I a (margin R H k) qs
  let J := Cuts.muted I mask
  obtain ⟨w,m,re,le⟩ := s.many_window (I:=J) (qs:=qs) ep pos nd lim
    (Scales.mask_light mask pos lim light) seg (muted_small sm mask) center
    ⟨sel.mem,sel.bad,sel.spaced⟩ (by omega) Rat.le_refl
  refine ⟨w,(listed I x y size).2,m,?_,?_⟩
  · rw [← muted_reward I x y xs keep]
    exact re
  unfold J at le
  rw [muted_length,muted_length] at le
  change length I x y w ≤ 2*length I x y xs - (I.d a y - I.d a x) -
    (span I qs/2 - 33*Scales.tolerance E R) at le
  grind

omit [DecidableEq V] in
theorem contains {l r : Rat} {pre post : List V} (nn : 0 ≤ R)
    (lim : Strip.Limited I a R (route x y xs))
    (h : Border I a t l r x y xs pre post)
    (lo : I.d a e.1-R-reach R H k ≤ l) (hi : r ≤ I.d a f.1+R+reach R H k)
    (me : e ∈ qs) (mf : f ∈ qs) :
    ∀ z ∈ route x y xs, Band.zone I a (margin R H k) qs z = true := by
  intro z m
  have lower := Strip.right_bound nn lim m
  have upper := Strip.left_bound (xs:=x::xs) (x:=y) nn lim m
  have := h.start
  have := h.finish
  rw [zone_iff]
  unfold margin
  exact ⟨⟨e,me,by grind⟩,⟨f,mf,by grind⟩⟩

end Orienteering.Discount.Carve.Band
