import Orienteering.BandAxisSupport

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

def links : List (Part V) → Pairs V
  | [] => []
  | .gap _ :: ps => links ps
  | .win _ w _ :: ps => w.links ++ links ps

theorem transition_eq (s : Settings V) (I : Instance V) (w : Guess V) :
    (board s I w).transitions = links w.steps := by
  cases w with
  | mk aa bb ps =>
    simp only [board]
    induction ps with
    | nil => rfl
    | cons t ps ih =>
      cases t with
      | gap => exact ih
      | win => exact congrArg (_ ++ ·) ih

theorem last_eq (s : Settings V) (I : Instance V) (w : Guess V) :
    (board s I w).last = s.y := by
  cases w with
  | mk aa bb ps =>
    simp only [board]
    induction ps with
    | nil => rfl
    | cons t ps ih => cases t <;> exact ih

/-- Discarded trips need not be short individually in terms of the
flow radius. Their total price controls every connector. -/
structure Connects (I : Instance V) (w : Guess V) (vs : List V) (α : Rat) : Prop where
  cost : total (metric I) (links w.steps) ≤ α
  ends : ∀ e ∈ links w.steps, e.1 ∈ centres w.steps ∧ e.2 ∈ vs

omit [DecidableEq V] in
theorem Connects.short (conn : Connects I w vs α) (m : e ∈ links w.steps) :
    I.d e.1 e.2 ≤ α :=
  Rat.le_trans (one_le _ (f := metric I) (fun _ _ => I.nonneg _ _) m) conn.cost

theorem link_free (sep : Separate s.p s.x s.y s.β w)
    (lip : ∀ u v, s.p v - s.p u ≤ J.d u v)
    (m : e.1 ∈ centres w.steps) (cost : J.d e.1 e.2 ≤ 4*s.β)
    (h : Gap.Slot V) (mh : h ∈ (plan s J w).gaps) : ¬ Gap.usable h e := by
  have nn := J.nonneg e.1 e.2
  have zero : J.d e.1 e.1 ≤ 4*s.β := by rw [J.diag]; grind
  rcases within_side sep lip m mh with l|r
  · simp [Gap.usable,l _ cost,l _ zero]
  simp [Gap.usable,r _ cost,r _ zero]

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
