import Orienteering.BitsBoth

namespace Orienteering.Bits

open Refine Growth Growth.Completion.Restricted.Series.Loops
open Discount.Carve.Band.Boundary
variable {V : Type} {I : Instance V} {x y a : V} {b n k j l m c : Nat} {R t g : Rat}

def coordinateBits (b n : Nat) := 3*b + 2*n + 3

theorem Raw.interpolate (h : Raw b I) (x y v : V) (le : k ≤ n) :
    Size (coordinateBits b n) (interpolant I x y n k v) := by
  have d := ((h.dist y v).sub (h.dist x v)).div (Size.index (Nat.le_refl (n+1)))
  exact ((h.dist x v).add ((Size.index le).mul d)).mono (by unfold coordinateBits; omega)

theorem Raw.coordinate (h : Raw b I) (u : Node V n) (v : V) :
    Size (coordinateBits b n) (coordOf I u v) := by
  rcases u with x | ⟨x,y,i⟩
  · exact (h.dist x v).mono (by unfold coordinateBits; omega)
  · exact h.interpolate _ _ _ i.isLt

def subdivisionBits (b n : Nat) := coordinateBits b n + coordinateBits b n + 1

theorem Raw.subdivision (h : Raw b I) (n : Nat) :
    Raw (subdivisionBits b n) (subdivide I n) := by
  constructor
  · intro x y
    apply Size.peak
    intro v
    simp only [Prune.Trim.gap]
    split
    · exact (h.coordinate y v).sub (h.coordinate x v)
    · exact (h.coordinate x v).sub (h.coordinate y v)
  · intro u
    cases u with
    | inl x => exact (h.prize x).mono (by unfold subdivisionBits coordinateBits; omega)
    | inr _ => exact Size.zero _

theorem Raw.muted (h : Raw b I) (P : V → Bool) : Raw b (Cuts.muted I P) := by
  refine ⟨h.dist,?_⟩
  intro v
  simp only [Cuts.muted]
  split
  · exact h.prize v
  · exact Size.zero _

theorem Raw.focus (h : Raw b I) (x : V) (P : V → Bool) : Raw b (focused I x P) := by
  refine ⟨fun u v => h.dist _ _,?_⟩
  intro v
  simp only [focused]
  split
  · exact h.prize v
  · exact Size.zero _

theorem Raw.redirect (h : Raw b I) (p : V → Rat) (z : V) (nn : 0 ≤ t) :
    Raw (b+b+1) (metricAt I p z t nn) := by
  refine ⟨?_,fun v => (h.prize v).mono (by omega)⟩
  intro u v
  change Size _ (distance I p z t u v)
  unfold distance
  split
  · exact (h.dist u v).mono (by omega)
  · exact (h.dist _ _).add (h.dist _ _)

end Orienteering.Bits
