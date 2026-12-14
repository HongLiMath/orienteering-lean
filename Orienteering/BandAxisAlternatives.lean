import Orienteering.BandAxisUseScan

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


theorem alternatives (h : Data s I a R x y o) (b : V) :
    Serves s I a b .regular h.pos (peakArea I a R) x y o ∨
      Wins s I a b .saturated h.pos x y o ∨ Wins s I a b .dense h.pos x y o := by
  let m := stepsize s
  let J := subdivide I m
  let fs := Prune.Path.steps (.inl x) (.inl y) (via m x y o)
  let us := chain (.inl x) fs
  have tr : Trail (.inl x) (.inl y) fs := trail_steps ..
  have eq : us = refined m (route x y o) :=
    (chain_steps (.inl x) (.inl y) (via m x y o)).trans (refined_route ..).symm
  obtain ⟨nd,lim,sm,cap⟩ := expand_data h eq
  have pick := h.picks
  rw [← eq] at pick
  have pos := h.pos
  have rp : 0 < 125*R := by grind
  by_cases avail : Blocks.Available J (.inl a) (125*R) (minor R)
      (Blocks.widthFor (125*R) crowded) us
  · obtain ⟨ps,ds,scan⟩ := Blocks.scan_strip avail rp nd lim sm (window_scale s pos)
      (Calibration.scales pos).2.1 pick enough tr ⟨[],[],by simp [us]⟩ many
    exact (use_scan (b := b) h eq scan).imp_right Or.inl
  obtain ⟨ps,ds,wl,one,le⟩ := Blocks.dense_strip rp tr nd lim sm cap (window_scale s pos)
    pick (show 0 < crowded by decide) (Nat.le_refl requestCount) avail
  exact .inr (.inr (use_dense h eq wl one le))

end Calibration

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
