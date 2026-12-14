import Orienteering.BandAxisChordPast

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search


namespace Subdivision

variable {p q : Node V m} {b u w : V} {l r X Y Z W R : Rat} {xs ys : List V}

open RouteTable
variable {lo hi : Strip.State V} {o : List V}


theorem placed (d₀ : Draft V) (D : List V) (β : Rat) (nn : 0 ≤ ρ)
    (src : Strip.loc a b lo = x) (mx : x ∈ vs) (my : y ∈ vs)
    (ok : Strip.Inside I a lo hi vs) :
    PlacedAt I a b (d₀.makeBook I a b) β ρ D (portId I d₀ lo) (portId I d₀ hi)
      lo hi x y vs := by
  refine ⟨⟨(port_node ..).trans src,portId_valid ..,portId_valid ..,?_,?_⟩,?_,?_,?_⟩
  · rw [port_past,port_past]; exact past_pair (ok x mx)
  · rw [port_past,port_past]; exact ok
  · rw [port_past]; exact fun _ no => False.elim (no Iff.rfl)
  · rw [port_past]; exact fun _ no => False.elim (no Iff.rfl)
  rw [port_past,port_past]
  exact initial_bounds nn (ok x mx).1 (ok y my).2

omit [DecidableEq V] in
theorem fine_to_small (h : Cuts.Fine I t x xs) (le : t ≤ 6*R) (a : V) :
    Strip.Small I a R (x::xs) := by
  induction xs generalizing x with
  | nil => trivial
  | cons y ys ih =>
    have hy := I.triangle a x y
    have d := h.1
    exact ⟨by grind,ih h.2⟩

omit [DecidableEq V] in
theorem refined_strip (pos : 0 ≤ R) (w : WithinStrip I a R x y o) (m : Nat) :
    let J := subdivide I m
    let vs := refined m (route x y o)
    Strip.Limited J (.inl a) (25*R) vs ∧ Strip.Small J (.inl a) (25*R) vs := by
  have fine : steps_le I (12*R) (route x y o) :=
    strip_fine pos w.limited w.small Rat.le_refl
  refine ⟨limited pos fine w.limited m,?_⟩
  have r := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (show 1 ≤ m+1 by omega)) (show 0 ≤ 12*R by grind)
  have step : Cuts.Fine I (((m+1:Nat):Rat)*(12*R)) x (o++[y]) :=
    strip_fine pos w.limited w.small (by grind)
  exact fine_to_small (expand_fine step) (by grind) _

end Subdivision

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
