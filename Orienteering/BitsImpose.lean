import Orienteering.BitsGeometry

namespace Orienteering.Bits

open Refine Growth Growth.Completion.Restricted.Series.Loops
open Discount.Carve.Band.Boundary
variable {V : Type} {I : Instance V} {x y a : V} {b n k j l m c : Nat} {R t g : Rat}

/-- Repeated redirection adds two distances from the preceding
metric. Their denominator is shared throughout all redirections. -/
theorem imposed (p : V → Rat) (nn : 0 ≤ t) (vs : List V)
    {D : Nat} (h : ∀ u v, Scale D b (I.d u v)) :
    (∀ u v, Scale D (b+vs.length) ((impose I p t nn vs).d u v)) ∧
    (impose I p t nn vs).w = I.w := by
  induction vs with
  | nil => exact ⟨h,rfl⟩
  | cons z zs ih =>
    refine ⟨?_,ih.2⟩
    intro u v
    rw [List.length_cons,← Nat.add_assoc]
    change Scale _ _ (distance (impose I p t nn zs) p z t u v)
    unfold distance
    split
    · exact (ih.1 u v).mono (Nat.le_succ _)
    · exact (ih.1 _ _).add (ih.1 _ _)

theorem Raw.impose (h : Raw b I) (p : V → Rat) (nn : 0 ≤ t) (vs : List V) :
    Raw (inputBits I.vertices.length b + vs.length) (impose I p t nn vs) := by
  obtain ⟨D,d⟩ := h.data (Size.zero _)
  obtain ⟨pair,eq⟩ := imposed p nn vs (I := I) d.dist
  have a := Nat.le_trans d.den (pow_mono (Nat.le_add_right _ vs.length))
  constructor
  · exact fun u v => (pair u v).size d.pos a
  · intro u
    rw [eq]
    exact ((d.prize u).mono (Nat.le_add_right ..)).size d.pos a

theorem Raw.common (h : Raw b I) (p : V → Rat) (x : V) (vs : List V) (nn : 0 ≤ t) :
    Raw (inputBits I.vertices.length b + vs.length)
      (Discount.Carve.Band.Boundary.common I p x vs t nn) :=
  (h.focus x (mask I p vs t)).impose (project I p x vs t) nn vs

theorem Raw.local_data [DecidableEq V] (h : Raw b I) (L : DP.Labels V) (i j : Nat) (a x : V)
    (vs : List V) (nn : 0 ≤ t) (f : V → Bool) :
    Raw (inputBits I.vertices.length b + vs.length)
      (Regions.Search.localMetric I L i j a x vs t nn f) :=
  ((h.focus x f).muted _).common _ x vs nn

end Orienteering.Bits
