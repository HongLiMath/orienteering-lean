import Orienteering.BandAxisPortion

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

def Bounds (I : Instance V) (a x y : V) (ρ : Rat) (l r : List V) :=
  (∀ z ∈ l, 16*I.d a z ≤ 16*I.d a x + 5*ρ) ∧
  (∀ z, 16*I.d a z < 16*I.d a y - 5*ρ → z ∈ r)

omit [DecidableEq V] in
theorem front_range (rn : 0 ≤ ρ) (I : Instance V) (a u v : V)
    (β : Rat) (D : List V) (φ : V → Bool) :
    let T := adjustedFront I a u v β ρ D φ
    let p := 2*(I.d a u + I.d a v)
    (∀ z ∈ T, 4*I.d a z ≤ p + ρ) ∧ (∀ z, 4*I.d a z < p - ρ → z ∈ T) := by
  intro T p
  unfold T p
  constructor
  · intro z m
    rw [front_test] at m
    split at m
    next h =>
      have k := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
      exact k.2
    grind
  intro z h
  rw [front_test]
  split
  next k =>
    have l := of_decide_eq_true ((Bool.and_eq_true _ _).mp k).2
    exact False.elim (Rat.not_le.mpr h l.1)
  grind

omit [DecidableEq V] in
theorem nested (rn : 0 ≤ ρ) (old : Bounds I a x y ρ l r)
    (left : 16*I.d a x + 9*ρ < 8*(I.d a u + I.d a v))
    (right : 8*(I.d a u + I.d a v) < 16*I.d a y - 9*ρ)
    (back : 8*(I.d a u-I.d a v) ≤ ρ)
    (β : Rat) (D : List V) (φ : V → Bool) :
    let T := adjustedFront I a u v β ρ D φ
    l ⊆ T ∧ T ⊆ r ∧ Bounds I a x u ρ l T ∧ Bounds I a v y ρ T r := by
  intro T
  obtain ⟨upper,lower⟩ := front_range rn I a u v β D φ
  refine ⟨?_,?_,⟨old.1,?_⟩,⟨?_,old.2⟩⟩
  · intro z m
    have := old.1 z m
    exact lower z (by grind)
  · intro z m
    have := upper z m
    exact old.2 z (by grind)
  · exact fun z h => lower z (by grind)
  intro z m
  have := upper z m
  grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
