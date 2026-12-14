import Orienteering.BandAxisRestore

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

def Adjusted (I : Instance V) (a u : V) (β ρ : Rat) (D lo hi : List V) :=
  ∀ z, ¬ (z ∈ lo ↔ z ∈ hi) → I.d u z ≤ ρ ∧ legal (I.d a) D β (u,z)

variable {D' : List V}

omit [DecidableEq V] in
theorem unchanged_members (h : Adjusted I a x β ρ D' l r) (z : V)
    (eq : legal (I.d a) D' β (x,z) → J.d x z = I.d x z) (far : ρ < J.d x z) :
    z ∈ l ↔ z ∈ r := by
  apply Classical.byContradiction
  intro no
  obtain ⟨d,leg⟩ := h _ no
  rw [eq leg] at far
  exact Rat.not_le.mpr far d

theorem outside_ends (nn : 0 ≤ β) (pos : 0 ≤ ρ)
    (hit : Contacts I a R β (posts x y w) (route x y zs))
    (keep : ∀ z ∈ route x y zs, trim c I x g β w z)
    (sub : posts x y w ⊆ D')
    (lc : Adjusted I a x β ρ D' (L.past i) (Strip.past I a lo))
    (rc : Adjusted I a y β ρ D' (L.past j) (Strip.past I a hi)) :
    SameOutside (space c I a x y g β nn w) x y ρ (assigned L i j) (betweenStates I a lo hi) := by
  intro v dx dy
  have le := unchanged_members lc v (legal_distance nn pos D' hit keep sub (.head _) dx) dx
  have re := unchanged_members rc v (legal_distance nn pos D' hit keep sub
    (show y ∈ route x y zs by simp [route]) dx) dy
  simp only [assigned,betweenStates,le,re]

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
