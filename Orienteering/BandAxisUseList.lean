import Orienteering.BandAxisServes

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Calibration
open Carve RouteTable Subdivision
variable {b : V} {R R' γ ε fee : Rat} {c : Parameters} {k k' : Nat}
  {edges marked : Pairs (Node V m)} {parts : List (Part (Node V m))}
  {area : Area I a R} {lo hi : Strip.State V} {o : List V}

open Series.Landmarks
open Carve.Band.Boundary
variable {s : Choice} {j : Mode} {pos : 0 < R}

variable {fs ds : Pairs (Node V (stepsize s))}
  {ps : List (Part (Node V (stepsize s)))}


theorem expand_data (h : Data s I a R x y o)
    (eq : chain (.inl x) fs = refined (stepsize s) (route x y o)) :
    let J := subdivide I (stepsize s)
    let vs := chain (.inl x) fs
    vs.Nodup ∧ Strip.Limited J (.inl a) (125*R) vs ∧ Strip.Small J (.inl a) (125*R) vs ∧
      Strip.Limited J (.inl a) (25*R) vs := by
  have pos := h.pos
  have np := Rat.le_of_lt pos
  have large := enlarged np h.w (stepsize s) (show 25*R ≤ 125*R by grind)
  dsimp only
  rw [eq]
  refine ⟨?_,?_,?_,(refined_strip np h.w _).1⟩
  · rw [refined_route]; exact large.once
  · rw [refined_route]; exact large.limited
  rw [refined_route]; exact large.small

theorem use_list (h : Data s I a R x y o)
    (eq : chain (.inl x) fs = refined (stepsize s) (route x y o))
    (wl : Blocks.WindowList (config s) (subdivide I (stepsize s)) (.inl a)
      (s.mesh R) (125*R) (widthOf R j) (charge s R) s.maximum (chain (.inl x) fs)
      (.inl x) (.inl y) fs ps ds)
    (cnt : windows ps ≤ many)
    (out : Exterior (subdivide I (stepsize s)) (.inl a) (outerBound R j)
      (chain (.inl x) fs) ds)
    (pay : RouteTable.allowance I R (error s R j) (route x y o)
      (guaranteed (subdivide I (stepsize s)) (.inl x) (.inl y) (widthOf R j)
        (((config s).C:Rat)*s.mesh R) ps (refined (stepsize s) (route x y o)).length) area) :
    Serves s I a b j h.pos area x y o := by
  intro lo hi src dst ok
  have pos := h.pos
  have sc := valid s j pos
  obtain ⟨nd,lim,sm,_⟩ := expand_data h eq
  have nets := h.nets j
  rw [← eq] at nets
  have z := wl.segment (by grind) nd lim sm sc.nn (range j pos).2.1 nets cnt
    (Nat.le_refl (config s).M) (Nat.le_refl (config s).U)
    (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt sc.gp))
    (by rw [total_charge]; exact Rat.le_refl)
  rw [eq] at out
  exact handle sc (Rat.le_of_lt pos) src dst ok h.w eq z out pay

end Calibration

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
