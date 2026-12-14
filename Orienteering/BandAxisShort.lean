import Orienteering.BandAxisBook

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

theorem short_dist (nn : 0 ≤ β) (L : DP.Labels V) (i j : Nat)
    (h : I.d (rep I a x us β f u) (rep I a x us β f v) ≤ 10*β) :
    (localMetric I L i j a x us β nn f).d u v =
      I.d (rep I a x us β f u) (rep I a x us β f v) := by
  let q := coord I a x us β f
  have lip (u v : V) : q v - q u ≤ I.d (rep I a x us β f u) (rep I a x us β f v) := by
    let d := rep I a x us β f
    have := I.triangle a (d u) (d v)
    change I.d a (d v) - I.d a (d u) ≤ I.d (d u) (d v)
    grind
  have rev := lip v u
  rw [I.symm] at rev
  have ok := short_edge q us β (Rat.le_trans rev h) (Rat.le_trans (lip u v) h)
  exact unchanged (focused (baseMetric I L i j x f) x (available I a x us β f)) nn ok

theorem short_original (nn : 0 ≤ β) (L : DP.Labels V) (i j : Nat)
    (hit : Contacts I a R β us vs) (keep : ∀ z ∈ vs, f z)
    (m : u ∈ vs) (k : v ∈ vs) (le : I.d u v ≤ 10*β) :
    (localMetric I L i j a x us β nn f).d u v = I.d u v := by
  have d := short_dist (I := I) (a := a) (x := x) (us := us) (f := f)
    (u := u) (v := v) nn L i j
  rw [rep_eq hit keep m,rep_eq hit keep k] at d
  exact d le

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
