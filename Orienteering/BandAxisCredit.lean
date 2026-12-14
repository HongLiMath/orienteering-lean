import Orienteering.BandAxisVacant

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


def netCredit (I : Instance V) (x y : V) (β α : Rat) (ps : List (Part V)) :=
  Transport.span I (reversals ps)/2 - ((markers x y ps).length:Rat)*(505*β) -
    allowanceFor I.vertices.length α ps

theorem marker_price (s : Settings V) (gs : List (Gap.Slot V)) :
    total (feeL s.x s.β) gs + total (feeR s.y s.β) gs =
      ((gs.flatMap (sides s)).length:Rat)*(505*s.β) := by
  induction gs with
  | nil => simp only [List.flatMap_nil,List.length_nil,total]; grind
  | cons z gs ih =>
    rw [total,total,List.flatMap_cons,List.length_append,Rat.natCast_add,Rat.add_mul,← ih]
    by_cases l : z.l = s.x <;> by_cases r : z.r = s.y <;>
      simp [sides,feeL,feeR,l,r] <;> grind

theorem credit_bound (card : J.vertices.length = I.vertices.length)
    (fromStart : s.p s.x = I.d a s.x) (toEnd : s.p s.y = I.d a s.y)
    (long : Transport.span I (reversals w.steps) ≤ Transport.span J (reversals w.steps)) :
    actualCharge s J w + netCredit I s.x s.y s.β s.α w.steps ≤ shiftCost J (plan s J w) I a s.x s.y := by
  have cred := exact_credit J s w
  rw [fromStart,toEnd] at cred
  have fee := marker_price s (board s J w).gaps
  rw [sides_eq] at fee
  have h : Transport.span I (reversals w.steps)/2 ≤ Transport.span J (reversals w.steps)/2 := by
    have twice (z : Rat) : z/2*2 = z := Rat.div_mul_cancel (by decide)
    have := twice (Transport.span I (reversals w.steps))
    have := twice (Transport.span J (reversals w.steps))
    grind
  simp only [actualCharge,netCredit,shiftCost,plan,card]
  unfold posts at fee
  unfold markers
  grind


end Search
end Orienteering.Growth.Completion.Restricted.Series.Loops.Regions
