import Orienteering.BandAxisTriple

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
theorem triple_allowed {δ : Rat} (hit : Contact I a o R β δ vs)
    (scale : γ ≤ R)
    (one : x = y ∨ (x,y) ∈ Orienteering.Grid.pairs vs)
    (two : y = z ∨ (y,z) ∈ Orienteering.Grid.pairs vs)
    (small : InOrderAt I a x y γ) (short : InOrderAt I a y z γ)
    (mid : Ambiguous I a x y z) :
    Carve.Band.Boundary.allowed (I.d a) o β (x,y) ∧
    Carve.Band.Boundary.allowed (I.d a) o β (y,z) ∧
    Carve.Band.Boundary.allowed (I.d a) o β (x,z) := by
  have nn := hit.nn
  have d := (triple_dist small short mid).2.2.2
  by_cases l : I.d a x ≤ I.d a o ∧ I.d a y ≤ I.d a o ∧ I.d a z ≤ I.d a o
  · simp only [Carve.Band.Boundary.allowed,decide_eq_true_eq]; grind
  by_cases r : I.d a o ≤ I.d a x ∧ I.d a o ≤ I.d a y ∧ I.d a o ≤ I.d a z
  · simp only [Carve.Band.Boundary.allowed,decide_eq_true_eq]; grind
  have xy := local_pair hit one (by grind) (by grind)
  have yz := local_pair hit two (by grind) (by grind)
  have sd := (triple_dist xy yz mid).2.2.2
  simp only [Carve.Band.Boundary.allowed,decide_eq_true_eq]
  grind

omit [DecidableEq V] in
theorem triple_legal (hit : Contacts I a R β D' vs)
    (scale : γ ≤ R) (rn : 8*γ ≤ ρ)
    (one : x = y ∨ (x,y) ∈ Orienteering.Grid.pairs vs)
    (two : y = z ∨ (y,z) ∈ Orienteering.Grid.pairs vs)
    (small : InOrderAt I a x y γ) (short : InOrderAt I a y z γ)
    (mid : Ambiguous I a x y z) :
    atEnd I a x β ρ D' y ∧ atEnd I a y β ρ D' z ∧ atEnd I a x β ρ D' z := by
  obtain ⟨l,r,s,_⟩ := triple_dist small short mid
  have h (o : V) (m : o ∈ D') := triple_allowed (hit _ m).1.choose_spec scale one two small short mid
  have := I.nonneg x y
  simp only [atEnd,Bool.and_eq_true,decide_eq_true_eq,legal_iff]
  exact ⟨⟨by grind,fun _ m => (h _ m).1⟩,⟨by grind,fun _ m => (h _ m).2.1⟩,
    by grind,fun _ m => (h _ m).2.2⟩

omit [DecidableEq V] in
theorem atEnd_swap (h : atEnd I a x β ρ D' y) : atEnd I a y β ρ D' x := by
  simp only [atEnd,Bool.and_eq_true,decide_eq_true_eq,legal_iff] at h ⊢
  exact ⟨by rw [I.symm]; exact h.1,fun z m => by rw [Carve.Band.Boundary.swap]; exact h.2 z m⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
