import Orienteering.BandAxisReady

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

def InOrderAt (I : Instance V) (a u v : V) (γ : Rat) :=
  I.d a u - I.d a v ≤ γ ∧
    (I.d u v ≤ γ ∨ I.d u v ≤ 2*(I.d a v-I.d a u))

def Ambiguous (I : Instance V) (a x y z : V) :=
  I.d a y + I.d a z ≤ 2*I.d a x ∨ 2*I.d a z ≤ I.d a x + I.d a y

omit [DecidableEq V] in
theorem triple_dist (a₁ : InOrderAt I a x y γ) (a₂ : InOrderAt I a y z γ)
    (mid : Ambiguous I a x y z) :
    I.d x y ≤ 4*γ ∧ I.d y z ≤ 4*γ ∧ I.d x z ≤ 8*γ ∧
    I.d a x - I.d a y ≤ 2*γ ∧ I.d a y - I.d a x ≤ 2*γ ∧
    I.d a y - I.d a z ≤ 2*γ ∧ I.d a z - I.d a y ≤ 2*γ ∧
    I.d a x - I.d a z ≤ 2*γ ∧ I.d a z - I.d a x ≤ 2*γ := by
  have := I.triangle x y z
  have h := I.nonneg x y
  have k := I.nonneg y z
  unfold InOrderAt at a₁ a₂
  unfold Ambiguous at mid
  grind

omit [DecidableEq V] in
theorem ordered_pair (nn : 0 ≤ γ) (lim : Strip.Limited I a γ vs)
    (order : x = y ∨ (x,y) ∈ Orienteering.Grid.pairs vs) : InOrderAt I a x y γ := by
  rcases order with rfl|m
  · simp only [InOrderAt,I.diag]; grind
  exact Orienteering.Grid.projection I nn (lim _ m)

omit [DecidableEq V] in
theorem local_pair {δ : Rat} (hit : Contact I a o R β δ vs)
    (order : x = y ∨ (x,y) ∈ Orienteering.Grid.pairs vs)
    (l : I.d a o - 2*R < I.d a x) (r : I.d a x < I.d a o + 2*R) :
    InOrderAt I a x y β := by
  apply Orienteering.Grid.projection I hit.nn
  intro bad
  rcases order with rfl|m
  · rw [I.diag]; exact hit.nn
  have := hit.near
  exact hit.clean.short m bad (by grind) (by grind)

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
