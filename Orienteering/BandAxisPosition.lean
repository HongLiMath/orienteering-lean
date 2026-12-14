import Orienteering.BandAxisStable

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

def Positioned (p : V → Rat) (x y : V) (β : Rat) (es : Pairs V) (vs : List V) :=
  ∀ e ∈ es, (e.1 ≠ x ∧ ∀ u ∈ vs, p u ≤ p e.1 + β) ∨
    (e.2 ≠ y ∧ ∀ u ∈ vs, p e.2 ≤ p u + β)

def BeforeOrAfter (x y : V) (es : Pairs V) (vs us : List V) :=
  ∀ e ∈ es, (e.1 ≠ x ∧ ∀ u ∈ us, u = e.1 ∨ (u,e.1) ∈ Orienteering.Grid.pairs vs) ∨
    (e.2 ≠ y ∧ ∀ u ∈ us, u = e.2 ∨ (e.2,u) ∈ Orienteering.Grid.pairs vs)

omit [DecidableEq V] in
theorem close_order {δ : Rat} (h : Contact I a z R β δ vs) :
    (u = z ∨ (u,z) ∈ Orienteering.Grid.pairs vs → I.d a u ≤ I.d a z + β) ∧
    (u = z ∨ (z,u) ∈ Orienteering.Grid.pairs vs → I.d a z ≤ I.d a u + β) := by
  have := h.nn
  have := h.pos
  constructor
  · rintro (rfl|pair)
    · grind
    have back := Strip.backtrack (Rat.le_of_lt h.pos) h.cap pair
    have tr := I.triangle a z u
    rw [I.symm z u] at tr
    by_cases big : I.d a z < I.d a u
    · have := h.local_pair pair (by grind) (by grind)
      grind
    grind
  rintro (rfl|pair)
  · grind
  have tr := I.triangle a u z
  rw [I.symm u z] at tr
  have := h.local_pair pair (by grind) (by grind)
  grind

theorem position (hit : Contacts I a R β (posts x y w) vs)
    (ord : Ordered (I.d a) x y (posts x y w) (gaps w.steps) β)
    (sides : BeforeOrAfter x y (gaps w.steps) vs us) :
    Positioned (I.d a) x y β (gaps w.steps) us := by
  intro e m
  rcases sides e m with ⟨ne,l⟩|⟨ne,r⟩
  · obtain ⟨δ,h⟩ := (hit _ (ord.low e m ne)).1
    exact .inl ⟨ne,fun u mu => (close_order (u := u) h).1 (l _ mu)⟩
  obtain ⟨δ,h⟩ := (hit _ (ord.high e m ne)).1
  exact .inr ⟨ne,fun u mu => (close_order (u := u) h).2 (r _ mu)⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
