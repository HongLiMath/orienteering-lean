import Orienteering.BandAxisGeometry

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
variable {f : V → Bool}

/-- First restrict the candidate set around the flow tasks. The
original origin may itself be discarded, so retain the original
potential of the representative of each vertex. -/
def axis (I : Instance V) (a x : V) (f : V → Bool) (v : V) :=
  I.d a (retract x f v)

def available (I : Instance V) (a x : V) (us : List V) (β : Rat) (f : V → Bool) :=
  mask (focused I x f) (axis I a x f) us β

def rep (I : Instance V) (a x : V) (us : List V) (β : Rat) (f : V → Bool) (v : V) :=
  retract x f (retract x (available I a x us β f) v)

def coord (I : Instance V) (a x : V) (us : List V) (β : Rat) (f : V → Bool) :=
  project (focused I x f) (axis I a x f) x us β

omit [DecidableEq V] in
theorem axis_lip (I : Instance V) (a x : V) (f : V → Bool) (u v : V) :
    axis I a x f v - axis I a x f u ≤ (focused I x f).d u v := by
  have := I.triangle a (retract x f u) (retract x f v)
  change I.d a (retract x f v) - I.d a (retract x f u) ≤
    I.d (retract x f u) (retract x f v)
  grind

omit [DecidableEq V] in
theorem retained (hit : Contacts I a R β us vs) (keep : ∀ z ∈ vs, f z)
    (m : v ∈ vs) (x : V) : available I a x us β f v := by
  apply List.all_eq_true.mpr
  intro z mz
  have ze := keep z (hit z mz).1.choose_spec.member
  have ve := keep v m
  have ok := List.all_eq_true.mp (hit.retained m) z mz
  simp only [Carve.Band.Boundary.keep,close,axis,focused,retract,ze,ve,if_true,envelope] at ok ⊢
  exact ok

omit [DecidableEq V] in
theorem rep_eq (hit : Contacts I a R β us vs) (keep : ∀ z ∈ vs, f z)
    (m : v ∈ vs) (x : V) : rep I a x us β f v = v := by
  unfold rep
  rw [show retract x (available I a x us β f) v = v from if_pos (retained hit keep m x)]
  exact if_pos (keep v m)

omit [DecidableEq V] in
theorem coord_eq (hit : Contacts I a R β us vs) (keep : ∀ z ∈ vs, f z)
    (m : v ∈ vs) (x : V) : coord I a x us β f v = I.d a v :=
  congrArg (I.d a) (rep_eq hit keep m x)

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
