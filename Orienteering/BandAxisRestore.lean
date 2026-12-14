import Orienteering.BandAxisPrecompute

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

variable {z₀ : V}

omit [DecidableEq V] in
theorem rep_or (I : Instance V) (a x : V) (us : List V) (β : Rat) (f : V → Bool) (v : V) :
    rep I a x us β f v = v ∨ rep I a x us β f v = x := by
  unfold rep retract
  split <;> split <;> simp_all

omit [DecidableEq V] in
theorem real_vertex (nn : 0 ≤ β) (pos : 0 ≤ ρ)
    (d : ρ < (Carve.Band.Boundary.common (focused I x f) (axis I a x f) x us β nn).d x v) :
    rep I a x us β f v = v := by
  rcases rep_or I a x us β f v with h|h
  · exact h
  have eq : rep I a x us β f x = x := (rep_or I a x us β f x).elim id id
  let p := coord I a x us β f
  have pp : p x = p v := congrArg (I.d a) (eq.trans h.symm)
  have ok : legal p us β (x,v) := short_edge p us β (by grind) (by grind)
  have e := unchanged (focused (focused I x f) x (available I a x us β f)) nn ok
  change ρ < (impose (focused (focused I x f) x (available I a x us β f)) p β nn us).d x v at d
  rw [e] at d
  change ρ < I.d (rep I a x us β f x) (rep I a x us β f v) at d
  rw [h,eq,I.diag] at d
  exact False.elim (Rat.not_le.mpr d pos)

theorem legal_distance (nn : 0 ≤ β) (pos : 0 ≤ ρ) (L : List V)
    (hit : Contacts I a R β (posts x y w) vs)
    (keep : ∀ z ∈ vs, trim c I x g β w z)
    (sub : posts x y w ⊆ L) (m : u ∈ vs)
    (d : ρ < (space c I a x y g β nn w).d x v)
    (le : legal (I.d a) L β (u,v)) :
    (space c I a x y g β nn w).d u v = I.d u v := by
  let us := posts x y w
  let f := trim c I x g β w
  let p := coord I a x us β f
  have r : rep I a x us β f v = v := real_vertex nn pos d
  have pv : p v = I.d a v := congrArg (I.d a) r
  have same (z : V) (mz : z ∈ vs) : p z = I.d a z := coord_eq hit keep mz x
  have ok : legal p us β (u,v) := by
    apply legal_iff.mpr
    intro z mz
    have keepZ := legal_iff.mp le z (sub mz)
    simp only [Carve.Band.Boundary.allowed,same u m,pv,same z (on_posts hit mz)]
    exact keepZ
  refine Eq.trans (unchanged (focused (focused I x f) x (available I a x us β f)) nn ok) ?_
  change I.d (rep I a x us β f u) (rep I a x us β f v) = _
  rw [r]
  exact congrArg (fun b => I.d b v) (rep_eq hit keep m x)

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
