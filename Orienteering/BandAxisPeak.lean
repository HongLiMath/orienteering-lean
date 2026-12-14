import Orienteering.BandAxisPaidTarget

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


open Carve.Band

omit [DecidableEq V] in
theorem old_pair (h : (x,y) ∈ Grid.pairs vs) (m : Nat) :
    (Sum.inl x,Sum.inl y) ∈ Grid.pairs (refined m vs) := by
  induction vs with
  | nil => simp [Grid.pairs] at h
  | cons u us ih =>
    rw [Grid.pairs] at h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨w,mem,eq⟩ := List.mem_map.mp h
      cases eq
      rw [refined,Grid.pairs]
      exact List.mem_append.mpr (.inl (List.mem_map.mpr
        ⟨.inl y,(expand_member x y us m).mpr mem,rfl⟩))
    have sub := ih h
    cases us with
    | nil => simp [Grid.pairs] at h
    | cons v zs =>
      rw [refined_pair,Grid.pairs]
      exact List.mem_append.mpr (.inr ((Strip.pairs_join ..).mpr (.inr (.inl sub))))

omit [DecidableEq V] in
theorem save_peak (pos : 0 < R)
    (eq : chain (.inl x) edges = refined m vs)
    (s : Blocks.Stored (subdivide I m) (.inl a) (medium R) (.inl x)
      edges marked (reversals parts)) (hit : (peakArea I a R).marks vs) :
    R ≤ Transport.span (subdivide I m) (reversals parts) := by
  obtain ⟨⟨u,w⟩,h,bad,len⟩ := hit
  have e := old_pair h m
  rw [← eq] at e
  have k : (subdivide I m).d (.inl u) (.inl w) = R := (original I m u w).trans len
  have sel := (s (.inl u,.inl w) (significant_iff.mpr
    ⟨e,by simpa only [Grid.bad,original] using bad,by change medium R < (subdivide I m).d (.inl u) (.inl w); rw [k]; exact (scales pos).2.2⟩)).1
  rw [← k]; exact sel

end Calibration

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
