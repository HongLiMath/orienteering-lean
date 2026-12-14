import Orienteering.BandAxisCompare

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

/-- A boundary that excludes an edge contributes one copy of the
diameter. After splitting at one boundary, no other boundary needs to
be paid for on both subedges. -/
def toll (p : V → Rat) (β cap : Rat) (x y z : V) :=
  if allowed p z β (x,y) then 0 else cap

omit [DecidableEq V] in
theorem split_toll {cap : Rat} (nn : 0 ≤ β) (pos : 0 ≤ cap)
    (h : ¬ allowed p z β (x,y)) (us : List V) :
    total (toll p β cap x z) us + total (toll p β cap z y) us ≤
      total (toll p β cap x y) us := by
  induction us with
  | nil => simp only [total]; grind
  | cons u us ih =>
    have sub : toll p β cap x z u + toll p β cap z y u ≤ toll p β cap x y u := by
      have mid : Carve.Band.Boundary.between p x z y := by
        simp only [allowed,decide_eq_true_eq] at h
        unfold Carve.Band.Boundary.between
        grind
      unfold toll
      by_cases o : allowed p u β (x,y)
      · obtain ⟨l,r⟩ := allowed_closed p u β _ _ _ mid o
        rw [if_pos l,if_pos r,if_pos o,Rat.zero_add]
        exact Rat.le_refl
      have one : allowed p u β (x,z) ∨ allowed p u β (z,y) := by
        unfold Carve.Band.Boundary.between at mid
        simp only [allowed,decide_eq_true_eq]
        grind
      rw [if_neg o]
      rcases one with l | r
      · rw [if_pos l,Rat.zero_add]; split <;> grind
      rw [if_pos r,Rat.add_zero]; split <;> grind
    rw [total,total,total]
    grind

omit [DecidableEq V] in
theorem distance_toll {cap : Rat} (I : Instance V) (p : V → Rat) (nn : 0 ≤ β)
    (bound : ∀ x y, I.d x y ≤ cap) (us : List V) (x y : V) :
    (impose I p β nn us).d x y ≤ cap + total (toll p β cap x y) us := by
  have pos := Rat.le_trans (I.nonneg x x) (bound x x)
  induction us generalizing x y with
  | nil => rw [impose,total,Rat.add_zero]; exact bound _ _
  | cons z us ih =>
    rw [impose,total]
    by_cases pass : allowed p z β (x,y)
    · rw [same _ nn pass,toll,if_pos pass,Rat.zero_add]
      exact ih x y
    have c : close p z β z := by simp [close]; grind
    apply Rat.le_trans (via_gate _ c x y)
    have add := split_toll nn pos pass us
    have l := ih x z
    have r := ih z y
    rw [toll,if_neg pass]
    unfold Carve.Band.Boundary.fee
    grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
