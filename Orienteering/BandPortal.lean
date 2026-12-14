import Orienteering.BandMetric

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

/-- Discard rewards at vertices that would violate the contact bound.
Such vertices are represented by the centre in the working metric. -/
def keep (I : Instance V) (p : V → Rat) (z : V) (t : Rat) (v : V) :=
  !(close p z t v) || decide (I.d z v ≤ 500*t)

def image (I : Instance V) (p : V → Rat) (z : V) (t : Rat) :=
  retract z (keep I p z t)

def projection (I : Instance V) (p : V → Rat) (z : V) (t : Rat) (v : V) :=
  p (image I p z t v)

def working (I : Instance V) (p : V → Rat) (z : V) (t : Rat) (nn : 0 ≤ t) :=
  metricAt (focused I z (keep I p z t)) (projection I p z t) z t nn

theorem image_center (I : Instance V) (p : V → Rat) (z : V) (t : Rat) :
    image I p z t z = z := retract_first ..

theorem kept (h : keep I p z t v) :
    image I p z t v = v := if_pos h

theorem below (I : Instance V) (p : V → Rat) (z : V) (nn : 0 ≤ t) (u v : V) :
    I.d (image I p z t u) (image I p z t v) ≤ (working I p z t nn).d u v :=
  lower (focused I z (keep I p z t)) (projection I p z t) z t u v

theorem lip (nn : 0 ≤ t) (l : ∀ u v, p v - p u ≤ I.d u v) (u v : V) :
    projection I p z t v - projection I p z t u ≤ (working I p z t nn).d u v :=
  Rat.le_trans (l _ _) (below I p z nn u v)

theorem within (nn : 0 ≤ t) (h : close (projection I p z t) z t v) :
    (working I p z t nn).d z v ≤ 500*t := by
  have c : close (projection I p z t) z t z := by simp [close]; grind
  rw [working,same _ nn (two_steps c z v).2]
  change I.d (image I p z t z) (image I p z t v) ≤ _
  rw [image_center]
  by_cases k : keep I p z t v
  · rw [kept k]
    simp only [close,projection,image_center,kept k] at h
    change close p z t v = true at h
    simpa [keep,h] using k
  rw [show image I p z t v = z from if_neg k,I.diag]
  grind

def left (p : V → Rat) (z : V) (t : Rat) (u : V) := decide (p u ≤ p z + 5*t)

theorem portal (I : Instance V) (p : V → Rat) (z : V) (nn : 0 ≤ t)
    (legal : ∀ e ∈ es, allowed (projection I p z t) z t e) :
    let q := projection I p z t
    Gap.Portal (working I p z t nn) es q z (left q z t) t (505*t) := by
  intro q
  refine .inr ⟨⟨by simp [left],?_,?_⟩,rfl⟩
  · intro u v m h
    have ok : allowed q z t (u,v) :=
      m.elim (legal _) (fun e => (swap q z t u v).symm ▸ legal _ e)
    simp only [allowed,decide_eq_true_eq] at ok
    grind
  intro v lo hi
  exact within nn (decide_eq_true ⟨lo,hi⟩)

theorem all_edges (I : Instance V) (p : V → Rat) (z : V) (nn : 0 ≤ t) (e : V × V) :
    Gap.Realizable (working I p z t nn) (allowed (projection I p z t) z t) 2 e :=
  expand ..

end Orienteering.Discount.Carve.Band.Boundary
