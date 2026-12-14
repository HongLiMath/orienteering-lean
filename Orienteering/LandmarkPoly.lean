import Orienteering.LandmarkWork

namespace Orienteering.Discount.Landmark
open DP Growth Growth.Param Growth.Completion.Restricted.Series
open Prune (Pairs)
variable {V : Type} [DecidableEq V] {I : Instance V} {x y z u v : V} {A : V → Bool}
  {fs : List (Frame V)} {lam D η t : Rat} {n p m k : Nat} {bs cs : List (Block V)} {b : Block V}
  {es qs ds H K ps old rest : Pairs V} {Z : Zone V} {ts : List (Trip V)} {e : V × V}

variable {r : Settings V} (ok : Valid I r x)

open Growth.Completion (onPath)
variable {pins : List V} {us vs : List (Trip V)}

variable {xs ys zs : List V}


open Poly

variable {f g : Nat → Nat}

theorem budget_poly (k : Nat) (cnt : Poly f) (pp : Poly g) :
    Poly fun N => budget k (f N) (g N) N := by
  have w := ((constant 1).times (cnt.plus (constant 1))).plus (constant 2)
  have it := pp.times (pp.times (w.times w))
  have len := (it.times ((constant 1).times (cnt.plus (constant 1)))).plus
    ((((constant 3).times input).times input).times input)
  let j := 2*k+2
  have size := (constant (2*j+4)).plus ((constant 4).times ((constant j).times len))
  have row := size.plus ((constant (3*j)).times ((constant 1).plus it))
  exact (Refine.list_poly input (2*k+1)).times row

/-- Counts over all guesses, including the rows which are not the
comparison order. These counts concern solver invocations, the
fractional iterations inside them, and the output walks. -/
theorem uniform_landmarks (k : Nat) (cnt : Poly f) (pp : Poly g) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (r : Settings V)
      (x u v : V), Valid I r x → r.count = f I.vertices.length →
      r.precision = g I.vertices.length →
      Growth.Param.visits (work r.count r.precision) (solve I r u v k) ≤
        C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,h⟩ := budget_poly k cnt pp
  refine ⟨C,d,?_⟩
  intro V eq I r x u v valid len acc
  apply Nat.le_trans (total_work valid u v k)
  rw [len,acc]
  exact h _

end Orienteering.Discount.Landmark
