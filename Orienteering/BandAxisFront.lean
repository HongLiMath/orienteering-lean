import Orienteering.BandAxisAdjust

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

def atEnd (I : Instance V) (a x : V) (β ρ : Rat) (D : List V) (u : V) :=
  decide (I.d x u ≤ ρ) && legal (I.d a) D β (x,u)

def atMidpoint (I : Instance V) (a x y : V) (ρ : Rat) (u : V) :=
  decide (2*(I.d a x + I.d a y) - ρ ≤ 4*I.d a u ∧
    4*I.d a u ≤ 2*(I.d a x + I.d a y) + ρ)

/-- Resolve an ambiguous midpoint only if the vertex is near both
ends of the connector along edges retained by the boundary tests. -/
def adjustedFront (I : Instance V) (a x y : V) (β ρ : Rat) (D : List V) (φ : V → Bool) :=
  I.vertices.filter fun z =>
    if (atEnd I a x β ρ D z && atEnd I a y β ρ D z) && atMidpoint I a x y ρ z then decide (φ z = φ x)
    else decide (2*I.d a z ≤ I.d a x + I.d a y)

omit [DecidableEq V] in
theorem front_test (I : Instance V) (a x y : V) (β ρ : Rat) (D : List V)
    (φ : V → Bool) (z : V) :
    z ∈ adjustedFront I a x y β ρ D φ ↔
      if (atEnd I a x β ρ D z && atEnd I a y β ρ D z) && atMidpoint I a x y ρ z then φ z = φ x
      else 2*I.d a z ≤ I.d a x + I.d a y := by
  rw [adjustedFront,List.mem_filter]
  have := I.complete z
  split <;> simp [this]

omit [DecidableEq V] in
theorem front_close (I : Instance V) (a x y : V) (β ρ : Rat) (D : List V) (φ : V → Bool) :
    let T := adjustedFront I a x y β ρ D φ
    Adjusted I a x β ρ D T (Strip.sides I a x y) ∧
    Adjusted I a y β ρ D T (Strip.sides I a x y) := by
  intro T
  have changed (z : V) (diff : ¬ (z ∈ T ↔ z ∈ Strip.sides I a x y)) :
      atEnd I a x β ρ D z ∧ atEnd I a y β ρ D z := by
    unfold T at diff
    rw [front_test,Strip.side_iff,Strip.leftOf] at diff
    split at diff
    · exact (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ (atMidpoint I a x y ρ z)).mp (by assumption)).1
    exact False.elim (diff Iff.rfl)
  have pins (u z : V) (h : atEnd I a u β ρ D z) :
      I.d u z ≤ ρ ∧ legal (I.d a) D β (u,z) := by
    simpa only [atEnd,Bool.and_eq_true,decide_eq_true_eq] using h
  exact ⟨fun z h => pins _ _ (changed z h).1,fun z h => pins _ _ (changed z h).2⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
