import Orienteering.BandAxisUseList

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


theorem use_scan (h : Data s I a R x y o)
    (eq : chain (.inl x) fs = refined (stepsize s) (route x y o))
    (scan : Blocks.Scan (config s) (subdivide I (stepsize s)) (.inl a)
      (s.mesh R) (125*R) (minor R) (medium R) (charge s R) s.maximum many
      (chain (.inl x) fs) (.inl x) (.inl y) fs ps ds) :
    Serves s I a b .regular h.pos (peakArea I a R) x y o ∨
      Wins s I a b .saturated h.pos x y o := by
  have pos := h.pos
  have small := accuracy s pos
  have ap := (valid s .regular pos).ap
  rcases scan.finish with full | done
  · right
    intro area
    have lim := (expand_data h eq).2.2.2
    have ext := exterior_of_limited (show 0 ≤ 25*R by grind) lim ds
    apply use_list (j := .saturated) h eq scan.toWindowList scan.count ext
    apply from_scan pos ap small scan.bounds scan.gain
    intro _
    have gain := scan.gain
    rw [full] at gain
    exact raised pos small gain
  left
  have out := done.exterior (valid s .regular pos).pos scan.seq.path.1
  apply use_list (j := .regular) h eq scan.toWindowList scan.count out
  apply from_scan pos ap small scan.bounds scan.gain
  intro hit
  exact rebate pos small (save_peak pos eq done hit)

theorem use_dense (h : Data s I a R x y o)
    (eq : chain (.inl x) fs = refined (stepsize s) (route x y o))
    (wl : Blocks.WindowList (config s) (subdivide I (stepsize s)) (.inl a)
      (s.mesh R) (125*R) (25*R) (charge s R) s.maximum (chain (.inl x) fs)
      (.inl x) (.inl y) fs ps ds)
    (one : windows ps = 1)
    (le : (crowded:Rat)*minor R ≤ Transport.span (subdivide I (stepsize s)) (reversals ps)) :
    Wins s I a b .dense h.pos x y o := by
  intro area
  have pos := h.pos
  have small := accuracy s pos
  have ap := (valid s .dense pos).ap
  have lim := (expand_data h eq).2.2.2
  have ext := exterior_of_limited (show 0 ≤ 25*R by grind) lim ds
  apply use_list (j := .dense) h eq wl (by rw [one]; exact wp) ext
  obtain ⟨nn,pay⟩ := surplus pos small ap le
  apply from_price (valid s .dense pos).nn ap small wl.bounds nn _ (fun _ => Rat.le_refl)
  rw [one,show ((1:Nat):Rat) = 1 from rfl,Rat.one_mul]
  exact pay

end Calibration

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
