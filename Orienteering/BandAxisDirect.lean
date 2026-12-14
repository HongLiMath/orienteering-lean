import Orienteering.BandAxisNest

namespace Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
open DP Prune Param Discount Refine
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z a v : V}
  {g t α β κ rad ρ η limit : Rat} {m n M B K U D H : Nat}
  {d : Layout V} {zs us vs anchors : List V} {es qs : Pairs V}
  {walks : Group V → Pairs V} {js : List Job}

namespace Search

open Carve.Band.Boundary
variable {s : Settings V} {w : Guess V} {p : V → Rat} {R : Rat} {J : Instance V}

variable {i j : Nat} {ports : List (Port V)} {b : V} {L : DP.Labels V}

variable {c : Parameters} {book : Book V} {save : Rat}

variable {f A : V → Bool} {S : List V} {u : V} {j₀ : Group V}

variable {e : V × V} {q : V → Rat}

variable {P Q : V → Bool} {base : Book V} {ps : List (Part V)}

open Carve.Band.Boundary.Whole.Sweep.Metered Poly

variable {lo hi : Strip.State V} {l r : List V} {φ : V → Bool} {γ : Rat}

variable {D' : List V} {lefts rights : List V} {o : V}

omit [DecidableEq V] in
/-- A comparison vertex more than five band widths from a post is
connected to that post for at most twice the projection difference.
This holds on either side, without guessing the order. -/
theorem to_post {δ : Rat} (hit : Contact I a z R β δ vs) (m : u ∈ vs)
    (low : I.d a u + 5*β < I.d a z) :
    I.d u z ≤ 2*(I.d a z - I.d a u) := by
  have nn := hit.nn
  have pos := hit.pos
  have tr := I.triangle a u z
  rcases Orienteering.Prefix.has_order m hit.member with eq|forward|back
  · rw [eq] at low; grind
  · have h := hit.cap (u,z) forward
    by_cases bad : Orienteering.Grid.bad I a (u,z)
    · have := h bad
      have := hit.local_pair forward (by grind) (by grind)
      grind
    exact Rat.not_lt.mp bad
  have d := Strip.backtrack (Rat.le_of_lt pos) hit.cap back
  have := hit.local_pair back (by grind) (by grind)
  rw [I.symm u z] at tr ⊢
  grind

omit [DecidableEq V] in
theorem from_post {δ : Rat} (hit : Contact I a z R β δ vs) (m : u ∈ vs)
    (high : I.d a z + 5*β < I.d a u) :
    I.d z u ≤ 2*(I.d a u - I.d a z) := by
  have nn := hit.nn
  have pos := hit.pos
  have tr := I.triangle a z u
  rcases Orienteering.Prefix.has_order hit.member m with eq|forward|back
  · rw [eq] at high; grind
  · have := hit.local_pair forward (by grind) (by grind)
    grind
  have d := Strip.backtrack (Rat.le_of_lt pos) hit.cap back
  have := hit.local_pair back (by grind) (by grind)
  rw [I.symm z u] at tr ⊢
  grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
