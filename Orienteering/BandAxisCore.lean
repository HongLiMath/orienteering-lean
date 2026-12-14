import Orienteering.BandAxisMute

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

/-- Keep the metric of the candidate but leave the ownership of
rewards unspecified. It can be computed before constructing states. -/
def space (c : Parameters) (I : Instance V) (a x y : V) (g β : Rat)
    (nn : 0 ≤ β) (w : Guess V) :=
  let f := trim c I x g β w
  Carve.Band.Boundary.common (focused I x f) (axis I a x f) x (posts x y w) β nn

theorem data_eq (c : Parameters) (I : Instance V) (L : DP.Labels V) (i j : Nat)
    (a y : V) (g : Rat) (nn : 0 ≤ β) (w : Guess V) :
    data c I L i j a y g β nn w =
      Cuts.muted (space c I a (L.vertex i) y g β nn w) (assigned L i j) :=
  mute_common ..

def far (J : Instance V) (x y : V) (ρ : Rat) (v : V) :=
  decide (ρ < J.d x v ∧ ρ < J.d y v)

def interior (J : Instance V) (x y : V) (ρ : Rat) (P : V → Bool) :=
  Cuts.muted J (fun v => far J x y ρ v && P v)

def SameOutside (J : Instance V) (x y : V) (ρ : Rat) (P Q : V → Bool) :=
  ∀ v, ρ < J.d x v → ρ < J.d y v → P v = Q v

omit [DecidableEq V] in
theorem same_interior (h : SameOutside J x y ρ P Q) :
    Cuts.muted (Cuts.muted J P) (far J x y ρ) = interior J x y ρ Q := by
  rw [mute_twice]
  unfold interior
  apply congrArg (Cuts.muted J)
  funext v
  by_cases k : far J x y ρ v
  · have r := of_decide_eq_true k
    rw [h v r.1 r.2]
  simp [Bool.eq_false_iff.mpr k]

omit [DecidableEq V] in
theorem near_ends (J : Instance V) (x y : V) (ρ : Rat) (P : V → Bool) :
    Cuts.closeToEnds (Cuts.muted J P) (far J x y ρ) x y ρ := by
  intro v h
  simp [far] at h
  change J.d x v ≤ ρ ∨ J.d y v ≤ ρ
  by_cases l : J.d x v ≤ ρ
  · exact .inl l
  exact .inr (Rat.not_lt.mp (h (Rat.not_le.mp l)))

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
