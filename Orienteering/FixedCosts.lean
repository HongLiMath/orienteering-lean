import Orienteering.Asymptotics

/-! The fixed part of the scan bound is a univariate polynomial.
In particular its constants do not depend on any instance data. -/
namespace Orienteering.Poly
open Program
theorem succ : Poly (fun n => n+1) := input.plus (constant 1)

theorem square : Poly (fun n => n*n) := input.times input

theorem space : Poly Strip.space := (constant 2).plus (square.times (constant 2))

theorem cap : Poly (fun n => Strip.cap (n+1)) := ((constant 1536).times succ).times succ

theorem budgets : Poly Incident.budgetCount :=
  (input.times ((constant 2).times cap)).plus (constant 1)

theorem window : Poly (fun n => Prefix.width (n+1)) :=
  (cap.plus (constant 1)).times succ

theorem pool : Poly Adaptive.poolBound := budgets.plus (window.plus (constant 1))

theorem network : Poly Adaptive.m :=
  ((space.plus (constant 1)).plus (square.plus (space.times (space.times pool)))).plus succ

theorem graphs : Poly graphCount := square.plus (square.times square)

theorem cols : Poly (fun n => columns (n+1)+1) :=
  (((constant 256).times succ).times succ).plus (constant 1)

theorem cells : Poly (fun n => cellBound (n+1) (Adaptive.m n)) :=
  ((succ.plus network).plus (constant 1)).times cols

theorem passes : Poly (fun n => passBound (n+1) (Adaptive.m n)) := by
  have next := succ.plus (constant 1)
  exact (succ.times (next.times next)).plus (((constant 2).times succ).times network)

theorem compiled : Poly Adaptive.compiledBound := by
  have scans := (passes.times (cells.plus (cells.times (cells.plus cells)))).plus (cols.times cells)
  exact (input.times (constant 2)).times (graphs.times scans)

theorem screen : Poly Incident.screenBound := by
  have pairs := budgets.plus budgets
  have passCost := pairs.plus (pairs.times pairs)
  have tests := (budgets.times ((constant 1).plus square)).times (budgets.plus (constant 1))
  exact ((constant 2).times (input.times passCost)).plus (budgets.plus tests)

theorem generation : Poly (fun n => Adaptive.multiple n (Incident.screenBound n)) :=
  (input.times (constant 2)).times (square.times (space.times (space.times screen)))

theorem finalScan : Poly General.finalBound := by
  have k := graphs.times cols
  have first := ((constant 2).times input).times (succ.plus (constant 3))
  have rest := (constant 2).times (succ.plus (constant 1))
  exact (input.times (k.plus k)).times ((first.plus rest).plus (constant 2))

theorem fixed : Poly Adaptive.fixedBound := (generation.plus compiled).plus finalScan

end Orienteering.Poly

namespace Orienteering.Adaptive

theorem separated :
    ∃ C d : Nat, ∀ {V : Type} (I : Instance V) [DecidableEq V] (s t : V) (B : Rat),
      work I s t B ≤ C * (I.vertices.length + 1)^d + eachStrip I s t (fallback I) := by
  obtain ⟨C,d,h⟩ := Poly.fixed
  exact ⟨C,d,fun I _ s t B => Nat.le_trans (work_bound I s t B)
    (Nat.add_le_add_right (h I.vertices.length) _)⟩

end Orienteering.Adaptive
