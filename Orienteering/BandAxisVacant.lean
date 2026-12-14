import Orienteering.BandAxisTop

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

variable {k k' : Nat} {bs ds : Pairs V}


def windows : List (Part V) → Nat
  | [] => 0
  | .gap _ :: ps => windows ps
  | .win _ _ _ :: ps => windows ps + 1

def markers (x y : V) (ps : List (Part V)) := (gaps ps).flatMap (ends x y)

def allowanceFor (N : Nat) (α : Rat) (ps : List (Part V)) :=
  if windows ps = 0 then shareOf N α else 9*α

def actualCharge (s : Settings V) (I : Instance V) (w : Guess V) :=
  let b := plan s I w
  total (feeL s.x s.β) b.gaps + total (feeR s.y s.β) b.gaps +
    allowanceFor I.vertices.length s.α w.steps - (board s I w).gain I/2

theorem empty_layout (s : Settings V) (I : Instance V) (w : Guess V)
    (none : windows w.steps = 0) :
    (board s I w).groups = [] ∧ (board s I w).transitions = [] := by
  cases w with
  | mk Z P ps =>
    simp only [board] at *
    induction ps with
    | nil => exact ⟨rfl,rfl⟩
    | cons t ps ih =>
      cases t with
      | win => simp [windows] at none
      | gap => exact ih none

theorem Windows.no_steps (h : Windows c I a x y g vs bs ps es n) (none : windows ps = 0) :
    es = [] := by
  induction h with
  | stop => rfl
  | gap _ _ ih => exact ih none
  | win => simp [windows] at none

theorem empty_clock {A : V → Bool} {b : Completion.Plan V}
    {L R : Gap.Slot V → Rat}
    (pl : Placement I A b d g t rad κ α β L R anchors walks n)
    (ng : d.groups = []) (nl : d.transitions = []) :
    Placement I A b d g 0 rad κ α β L R anchors walks n := by
  exact ⟨pl.first,pl.last,pl.gaps,pl.fixed,pl.pins,pl.expand,pl.geo,
    by simp [ng],by simp [nl],⟨pl.samples.fixed,by simp [ng]⟩,pl.apart,pl.skip,
    pl.fits,pl.loc,pl.comp,pl.margin⟩

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
