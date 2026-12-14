import Orienteering.BandWork
import Orienteering.CarveAnyWindow

namespace Orienteering.Discount.Carve.Band
open DP Growth Prune.Path
variable {V : Type} {I : Instance V} {a x y z u v : V} {xs ys vs : List V}
    {R t H L : Rat} {k n : Nat} {qs es : List (V × V)} {e f : V × V}

open Growth.Completion.Restricted.Series.Landmarks
variable [DecidableEq V] {q slots E : Nat} {δ : Rat}

/-- The endpoints and pairs are taken from input tables. For all quotas
arising from a comparison in the ball, the very same output table
contains an interpolated walk. -/
theorem interpolate (s : Scales slots (variationFactor q) E)
    (ep : 256 ≤ E) (pos : 0 < R) (low : t < R) (room : 0 < k) (cap : 2*k+1 ≤ slots)
    (nd : vs.Nodup) (lim : Strip.Limited I a R vs)
    (light : AllLight I a R q s.fineDepth vs)
    (sub : List.IsInfix (route x y xs) vs) (sm : Strip.Small I a R (route x y xs))
    (center : ∀ z ∈ route x y xs, I.d x z ≤ (settingFor q s.fineDepth R).width)
    (hit : Strip.Hit I a R (route x y xs)) :
    ∃ qs ∈ choices I k, requests x y qs ∈ demands I x y k ∧
      Packed I a R t k (route x y xs) qs ∧ R ≤ Transport.span I qs ∧
      ∃ w ∈ s.library I a R x y, reward I x y xs ≤ reward I x y w ∧
        length I x y w + (I.d a y - I.d a x) + Transport.span I qs/2 ≤
          2*length I x y xs + 33*Scales.tolerance E R := by
  obtain ⟨qs,p,e,m,h⟩ := choose_max (Rat.le_of_lt pos) low room hit
  obtain ⟨l,r⟩ := listed I x y p.size
  have count := p.size
  obtain ⟨w,mem,re,le⟩ := s.many_window ep pos nd lim light sub sm center
    p.toSelection (by omega) Rat.le_refl
  exact ⟨qs,l,r,p,by rw [← h]; exact sum_member I m,w,mem,re,by grind⟩

end Orienteering.Discount.Carve.Band
