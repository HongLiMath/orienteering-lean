import Orienteering.BandAxisLegal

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
/-- Only triples whose midpoint decision can be wrong use the
bounds at scale γ. Other vertices need no local bound. -/
theorem partition_front (hit : Contacts I a R β D' vs)
    (scale : γ ≤ R) (rn : 8*γ ≤ ρ)
    (step : (x,y) ∈ Orienteering.Grid.pairs vs)
    (before : ∀ z ∈ lefts, z = x ∨ (z,x) ∈ Orienteering.Grid.pairs vs)
    (after : ∀ z ∈ rights, y = z ∨ (y,z) ∈ Orienteering.Grid.pairs vs)
    (ruleL : ∀ z ∈ lefts, I.d a x + I.d a y < 2*I.d a z →
      InOrderAt I a z x γ ∧ InOrderAt I a x y γ)
    (ruleR : ∀ z ∈ rights, 2*I.d a z ≤ I.d a x + I.d a y →
      InOrderAt I a x y γ ∧ InOrderAt I a y z γ)
    (l : ∀ z ∈ lefts, φ z = φ x) (r : ∀ z ∈ rights, φ z ≠ φ x) :
    let p := adjustedFront I a x y β ρ D' φ
    (∀ z ∈ lefts, z ∈ p) ∧ (∀ z ∈ rights, z ∉ p) := by
  intro p
  constructor
  · intro z m
    unfold p
    rw [front_test]
    split
    · exact l z m
    next no =>
      apply Rat.not_lt.mp
      intro bad
      obtain ⟨u,v⟩ := ruleL z m bad
      have h := triple_legal hit scale rn (before _ m) (.inr step) u v (.inl (Rat.le_of_lt bad))
      have d := (triple_dist u v (.inl (Rat.le_of_lt bad))).2.2.2
      exact no ((Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
        ⟨atEnd_swap h.1,atEnd_swap h.2.2⟩,decide_eq_true (by grind)⟩)
  intro z m
  unfold p
  rw [front_test]
  split
  · exact r z m
  next no =>
    intro bad
    obtain ⟨u,v⟩ := ruleR z m bad
    have h := triple_legal hit scale rn (.inr step) (after _ m) u v (.inr bad)
    have d := (triple_dist u v (.inr bad)).2.2.2
    exact no ((Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
      ⟨h.2.2,h.2.1⟩,decide_eq_true (by grind)⟩)

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
