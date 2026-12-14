import Orienteering.BandAxisInput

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

def saving (I : Instance V) (β α : Rat) (w : Guess V) :=
  Transport.span I (reversals w.steps)/2 - ((gaps w.steps).length:Rat)*(1010*β) - 9*α

theorem reversal_distances {f : V → Bool} (nn : 0 ≤ β) (L : DP.Labels V) (i j : Nat)
    (hit : Contacts I a R β us (route x y zs))
    (keep : ∀ z ∈ route x y zs, f z)
    (inside : ∀ e ∈ es, e.1 ∈ route x y zs ∧ e.2 ∈ route x y zs) :
    Transport.span I es ≤ Transport.span (localMetric I L i j a x us β nn f) es := by
  let J := localMetric I L i j a x us β nn f
  induction es with
  | nil => exact Rat.le_refl
  | cons e es ih =>
    obtain ⟨⟨u,v⟩,rest⟩ := List.forall_mem_cons.mp inside
    have le := lower_distance I L i j a x us nn f e.1 e.2
    rw [rep_eq hit keep u,rep_eq hit keep v] at le
    change I.d e.1 e.2 ≤ J.d e.1 e.2 at le
    have more : Transport.span I es ≤ Transport.span J es := ih rest
    change I.d e.1 e.2 + Transport.span I es ≤ J.d e.1 e.2 + Transport.span J es
    grind

theorem saved (nn : 0 ≤ s.β)
    (fromStart : s.p s.x = I.d a s.x) (toEnd : s.p s.y = I.d a s.y)
    (long : Transport.span I (reversals w.steps) ≤ Transport.span J (reversals w.steps)) :
    charge s J w + saving I s.β s.α w ≤ shiftCost J (plan s J w) I a s.x s.y := by
  have cred := exact_credit J s w
  rw [fromStart,toEnd] at cred
  have fee := fee_bound nn s.x s.y (board s J w).gaps
  rw [show (board s J w).gaps.length = (gaps w.steps).length by rw [slots,List.length_map]] at fee
  have h : Transport.span I (reversals w.steps)/2 ≤ Transport.span J (reversals w.steps)/2 := by
    have twice (z : Rat) : z/2*2 = z := Rat.div_mul_cancel (by decide)
    have := twice (Transport.span I (reversals w.steps))
    have := twice (Transport.span J (reversals w.steps))
    grind
  simp only [charge,saving,shiftCost,plan]
  grind

end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
