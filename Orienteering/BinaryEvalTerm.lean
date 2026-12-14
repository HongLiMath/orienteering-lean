import Orienteering.BinaryClockPoly

namespace Orienteering.Binary

namespace Forest
open Bits Growth
variable {k m n b c j l i w H D : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {B t x y : Rat} {p q : Fraction}
    {s : State V} {a u v : V} {vs : List V} {A : V → Bool}
    {e : Event V} {o : Growth.Offer V}

variable {r : Snapshot V} {flags : List V}

variable {u₀ : Bid V} {os : List (Growth.Offer V)} {bs : List (Bid V)}

open Growth.Param (Cursor Term)
variable {c₀ : Cursor V}

variable {z : Clock V}
variable {z' : Clock V} {c₁ : Cursor V} {ts : List (Term V)} {e₀ : Param.Test V}

def evalTerm (T : Tables V) (k w : Nat) (z : Clock V) : Term V → Eval Fraction
  | .zero => ⟨zero,2⟩
  | .clock => ⟨z.time,2⟩
  | .cash x => ⟨(z.state.atV x).cash,scan k z.state+4⟩
  | .gap x y => slack T k w z.state x y
  | .halfGap x y =>
    let u := slack T k w z.state x y
    let d := half (gapBits k w) u.out
    ⟨d.out,u.work+d.work+4⟩

def termCost (k w : Nat) := scanCost k w+slackCost k w+cost (bidBits k w+1)+6

theorem FitsClock.eval_term (a : FitsClock I w z c₀) (h : Data k T I B) (i : Term V) :
    Holds (bidBits k w) (evalTerm T k w z i).out (Param.evalTerm I c₀ i) := by
  have le : w ≤ bidBits k w := by unfold bidBits gapBits; omega
  cases i with
  | zero => exact Holds.zero _
  | clock => exact ⟨a.time,a.clock.mono le⟩
  | cash x => exact (a.state.cash a.bound x).mono le
  | gap x y => exact (a.state.slack_holds h a.bound x y).mono (Nat.le_succ _)
  | halfGap x y =>
    simp only [evalTerm,Param.evalTerm,bidBits]
    exact half_holds (a.state.slack_holds h a.bound x y)

theorem FitsClock.term_work (a : FitsClock I w z c₀) (h : Data k T I B) (i : Term V) :
    (evalTerm T k w z i).work ≤ termCost k w := by
  have s := a.state.scan_work h a.bound
  cases i with
  | zero | clock | cash => simp only [evalTerm,termCost]; omega
  | gap x y =>
    have d := a.state.slack_work h a.bound x y
    simp only [evalTerm,termCost]
    omega
  | halfGap x y =>
    have d := a.state.slack_work h a.bound x y
    have e := half_work (gapBits k w) (slack T k w z.state x y).out
    simp only [evalTerm,termCost,bidBits]
    omega

end Forest

end Orienteering.Binary
