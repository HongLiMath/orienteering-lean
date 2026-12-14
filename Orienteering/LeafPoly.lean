import Orienteering.LeafMeasureRun
 
namespace Orienteering.Growth.Param.Wood.Measure
open Prune Meter
variable {V : Type} [DecidableEq V] {I : Instance V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {n k m h b j : Nat}

open Poly

theorem round_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly (fun n => oneRound (f n) (g n)) := by
  have twoQ : Poly (fun n => two (f n) (g n)) :=
    span_poly p (((constant 2).times q).plus (constant 4))
  have leafQ : Poly (fun n => leafWork (f n) (g n)) :=
    (((span_poly (p.plus p) ((((constant 4).times p).plus ((constant 2).times q)).plus (constant 10))).plus
      ((constant 12).times p)).plus ((constant 6).times (p.plus p))).plus (constant 6)
  have sp : Poly (fun n => spanCost (f n) (g n)) :=
    span_poly p (span_poly p (span_poly p (span_poly p (((constant 7).times q).plus (constant 16)))))
  have pre : Poly (fun n => beforeWork (f n) (g n)) :=
    span_poly p ((((constant 2).times twoQ).plus leafQ).plus (constant 6))
  have partQ : Poly (fun n => partWork (f n) (g n)) :=
    (((((twoQ.plus leafQ).plus twoQ).plus pre).plus (span_poly p twoQ)).plus sp).plus (constant 12)
  have small := span_poly p (q.plus (constant 3))
  have triple := (constant 3).times p
  have one : Poly (fun n => peelNode (f n) (g n)) :=
    ((((span_poly p partQ).plus (constant 2)).plus small).plus (constant 8)).plus triple
  have cap := (((constant 2).times p).plus (constant 1)).times one
  exact (((((span_poly p leafQ).plus (constant 2)).plus small).plus triple).plus cap).plus (constant 10)

def limit (n j : Nat) := n*oneRound n j+2

theorem limit_poly {f g : Nat → Nat} (p : Poly f) (q : Poly g) :
    Poly (fun n => limit (f n) (g n)) :=
  (p.times (round_poly p q)).plus (constant 2)

/-- Both outputs and a uniform cost bound, including zero-length
inputs and arbitrary lists of candidate blocks and deletion rules. -/
theorem evaluate_spec (sizes : Sizes I f bs ps n) (hx : xs.length ≤ n) (j : Nat) :
    let run := evaluate j I f bs ps xs xs.length
    run.out = (survivors f ps xs,plan I f bs ps xs) ∧
    run.out.1.length ≤ n ∧ run.out.2.length ≤ n ∧ run.work ≤ limit n j := by
  intro run
  have eq := evaluate_eq j I f bs ps xs xs.length
  refine ⟨eq,?_,?_,Nat.le_trans (evaluate_le sizes hx j _) (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ hx) _)⟩
  · unfold run
    rw [eq]
    exact Nat.le_trans (sweep_size f ps xs _) hx
  unfold run
  rw [eq]
  exact Nat.le_trans (removal_size I f bs ps xs _) hx

end Orienteering.Growth.Param.Wood.Measure
