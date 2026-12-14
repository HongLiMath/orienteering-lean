import Orienteering.LandmarkTotal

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

open Growth.Completion (unit credit)
open Batch (pin)
variable {s : Growth.State V} {F : List (Frame V)} {ρ : Rat} {out : Result V}

variable {w size : Rat} {points : List V}
open Prune.Path (steps)

open Loops.Accuracy (extent)
variable {a : V} {R : Rat} {o : List V} {J : Instance V}


open Poly

theorem all_poly (n k : Nat) : Poly (allBound n k) := by
  have cnt := input.plus (constant 1)
  have pp : Poly rate := (cnt.times cnt).times ((constant 12).times cnt)
  have w := ((constant 1).times (cnt.plus (constant 1))).plus (constant 2)
  have it := pp.times (pp.times (w.times w))
  have len := (it.times ((constant 1).times (cnt.plus (constant 1)))).plus
    ((((constant 3).times input).times input).times input)
  let j := 2*k+2
  have price := (constant (2*j+4)).plus ((constant 4).times ((constant j).times len))
  have row := price.plus ((constant (3*j)).times ((constant 1).plus it))
  have extra := (Reserve.fixed_power n).times
    ((constant (1+n)).plus ((constant n).times (((constant 2).times input).plus (constant 4))))
  have per := (((constant 2).times row).plus (constant 1)).plus extra
  exact (Refine.list_poly input 418).times ((Refine.list_poly input (2*k+1)).times per)

theorem uniform_menu (n k : Nat) :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (A : V → Bool)
      (lam w : Rat) (x u v : V), A x → 0 ≤ lam → 0 ≤ w →
      allWork I A lam x u v w n k ≤ C*(I.vertices.length+1)^d := by
  obtain ⟨C,d,h⟩ := all_poly n k
  exact ⟨C,d,fun _ _ I _ _ _ _ u v fixed pos nn =>
    Nat.le_trans (all_work fixed pos nn I u v n k) (h _)⟩

end Orienteering.Discount.Landmark
