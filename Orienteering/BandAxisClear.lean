import Orienteering.BandAxisDetour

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

theorem far_progress (nn : 0 ≤ β) (rn : 8*γ ≤ ρ) (pos : 0 ≤ γ)
    (hit : Contacts I a R β (posts x y w) vs)
    (keep : ∀ z ∈ vs, trim c I x g β w z)
    (mu : u ∈ vs) (mv : v ∈ vs) (h : InOrderAt I a u v γ)
    (far : 3*ρ < (space c I a x y g β nn w).d u v) :
    3*ρ < 2*(I.d a v - I.d a u) := by
  apply Rat.not_le.mp
  intro bad
  unfold InOrderAt at h
  exact Rat.not_le.mpr far (space_limit nn hit keep mu mv (by grind) bad (by grind))

theorem clear_nested (nn : 0 ≤ β) (rn : 8*γ ≤ ρ) (pos : 0 ≤ γ)
    (hit : Contacts I a R β (posts x y w) vs)
    (keep : ∀ z ∈ vs, trim c I x g β w z)
    (clear : Cuts.ClearEnds (space c I a x y g β nn w) x y ρ (fun z => φ z = true))
    (mx : x ∈ vs) (my : y ∈ vs) (mu : u ∈ vs) (mv : v ∈ vs)
    (left : φ v ≠ φ x) (right : φ u ≠ φ y)
    (xv : InOrderAt I a x v γ) (uy : InOrderAt I a u y γ)
    (lo : I.d a x - I.d a u ≤ γ) (hi : I.d a v - I.d a y ≤ γ)
    (back : I.d a u - I.d a v ≤ γ) (old : Bounds I a x y ρ l r) (D : List V) :
    let T := adjustedFront I a u v β ρ D φ
    l ⊆ T ∧ T ⊆ r ∧ Bounds I a x u ρ l T ∧ Bounds I a v y ρ T r := by
  have f := far_progress nn rn pos hit keep mx mv xv (by
    apply Rat.not_le.mp
    intro le
    have := clear.1 v le
    grind)
  have h := far_progress nn rn pos hit keep mu my uy (by
    apply Rat.not_le.mp
    intro le
    rw [Instance.symm] at le
    have := clear.2 u le
    grind)
  exact nested (by grind) old (by grind) (by grind) (by grind) β D φ

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
