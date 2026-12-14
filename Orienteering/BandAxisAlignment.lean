import Orienteering.BandAxisOrder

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

def beginAt (y : V) : List (Part V) → V
  | [] => y
  | .gap e :: _ => e.1
  | .win z _ _ :: _ => z

theorem first_eq (s : Settings V) (I : Instance V) (w : Guess V) :
    (board s I w).start = beginAt s.y w.steps := by
  cases w with
  | mk aa bb ps =>
    cases ps with
    | nil => rfl
    | cons t ps => cases t <;> rfl

/-- These tests on endpoint positions do not involve the local metric,
the filtered vertices, the multiplier, or either solution of a flow. -/
structure Aligned (I : Instance V) (a x y : V) (β : Rat) (w : Guess V) : Prop where
  start : x = beginAt y w.steps
  first : x ∈ w.anchors
  last : y ∈ w.anchors
  pins : posts x y w ⊆ w.anchors
  order : Ordered (I.d a) x y (posts x y w) (gaps w.steps) β
  sep : Separate (I.d a) x y β w

theorem Aligned.pinned (h : Aligned I a s.x s.y β w) (J : Instance V) :
    ∀ z ∈ (plan s J w).gaps, w.fixed z.l ∧ w.fixed z.r := by
  change ∀ z ∈ (board s J w).gaps, _
  rw [slots]
  intro z m
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
  change w.fixed e.1 ∧ w.fixed e.2
  constructor
  · by_cases eq : e.1 = s.x
    · rw [eq]; exact fixedAnchor h.first
    exact fixedAnchor (h.pins (h.order.low e me eq))
  by_cases eq : e.2 = s.y
  · rw [eq]; exact fixedAnchor h.last
  exact fixedAnchor (h.pins (h.order.high e me eq))

theorem Aligned.changed (h : Aligned I a x y β w) (st : centres w.steps ⊆ vs)
    (anchors : w.anchors ⊆ vs) (keep : ∀ z ∈ vs, f z)
    (hit : Contacts I a R β (posts x y w) vs) :
    let q := coord I a x (posts x y w) β f
    Ordered q x y (posts x y w) (gaps w.steps) β ∧ Separate q x y β w := by
  intro q
  have eq (z : V) (m : z ∈ vs) : q z = I.d a z := coord_eq hit keep m x
  have same (z : V) (m : z ∈ posts x y w) := eq z (anchors (h.pins m))
  exact ⟨same_order h.order (eq x (anchors h.first)) (eq y (anchors h.last)) same,
    same_side h.order h.sep same (fun _ m => eq _ (st m))⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
