import Orienteering.BandAxisIssue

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

omit [DecidableEq V] in
theorem mute_twice (I : Instance V) (A f : V → Bool) :
    Cuts.muted (Cuts.muted I A) f = Cuts.muted I (fun v => f v && A v) := by
  have h : (fun v => if f v then (if A v then I.w v else 0) else 0) =
      (fun v => if f v && A v then I.w v else 0) := by
    funext v
    cases f v <;> simp
  unfold Cuts.muted
  simp only [h]

omit [DecidableEq V] in
theorem mute_focus (I : Instance V) (x : V) (A f : V → Bool) :
    focused (Cuts.muted I A) x f = Cuts.muted (focused I x f) A := by
  have h : (fun v => if f v then (if A v then I.w v else 0) else 0) =
      (fun v => if A v then (if f v then I.w v else 0) else 0) := by
    funext v
    cases f v <;> cases A v <;> simp
  unfold focused Cuts.muted
  simp only [h]

omit [DecidableEq V] in
theorem mute_distance (I : Instance V) (A : V → Bool) (p : V → Rat) (z : V) (β : Rat) :
    distance (Cuts.muted I A) p z β = distance I p z β := by
  funext u v
  have same (us : List V) : Carve.Band.Boundary.best (Cuts.muted I A) z u v us =
      Carve.Band.Boundary.best I z u v us := by
    induction us with
    | nil => rfl
    | cons b us ih =>
      rw [Carve.Band.Boundary.best,Carve.Band.Boundary.best,ih]
      rfl
  unfold distance gate
  rw [same]
  rfl

omit [DecidableEq V] in
theorem mute_impose (I : Instance V) (nn : 0 ≤ β) (p : V → Rat)
    (us : List V) (A : V → Bool) :
    impose (Cuts.muted I A) p β nn us = Cuts.muted (impose I p β nn us) A := by
  induction us with
  | nil => rfl
  | cons z us ih =>
    rw [impose,impose,ih]
    unfold metricAt
    simp only [mute_distance]
    rfl

omit [DecidableEq V] in
theorem mute_common (I : Instance V) (nn : 0 ≤ β) (p : V → Rat)
    (us : List V) (x : V) (A : V → Bool) :
    Carve.Band.Boundary.common (Cuts.muted I A) p x us β nn =
      Cuts.muted (Carve.Band.Boundary.common I p x us β nn) A := by
  unfold Carve.Band.Boundary.common
  rw [mute_focus,mute_impose]
  rfl

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
