import Orienteering.BinarySelect

namespace Orienteering.Binary

open Poly Bits Growth.Completion.Restricted.Series.Loops.Regions.Search
open Evaluation
variable {f g : Nat → Nat}


theorem width_poly (h : Poly f) : Poly fun i => width (f i) :=
  let s := h.plus (constant 1)
  (s.times s).plus h

theorem read_poly (h : Poly f) : Poly fun i => readCost (f i) :=
  (((h.times h).plus h).times ((constant 4).times (h.plus (constant 1)))).plus (constant 2)

theorem travel_poly (h : Poly f) : Poly fun i => travelStep (f i) :=
  ((read_poly h).plus (add_poly ((width_poly h).plus (constant 1)))).plus (constant 8)

theorem collect_poly (h : Poly f) : Poly fun i => collectStep (f i) :=
  let s := ((h.plus (constant 3)).times ((constant 2).times (h.plus (constant 1)))).plus
    (constant 1)
  ((s.plus (read_poly h)).plus (add_poly ((width_poly h).plus (constant 1)))).plus
    (constant 8)

theorem prefer_poly (h : Poly f) : Poly fun i => preferCost (f i) :=
  let d := ((h.plus (constant 1)).times (travel_poly h)).plus (read_poly h)
  let u := (constant 2).times ((h.times (collect_poly h)).plus (constant 1))
  let c := (constant 2).times (less_poly ((width_poly h).plus (constant 1)))
  (((d.plus u).plus c).plus (constant 2)).plus
    ((constant 4).times ((h.plus h).plus (constant 6)))

theorem select_poly (h : Poly f) (a : Poly g) :
    Poly fun i => selectCost (f i) (g i) :=
  (a.times ((prefer_poly h).plus (constant 6))).plus (constant 1)

def finalTime (N b : Nat) := selectCost (N+b) (totalCost Calibration.choice N)

theorem final_time_poly : Bivariate finalTime := fun u v =>
  select_poly (u.plus v) (Growth.Completion.Restricted.Series.Loops.composed
    (total_cost_poly Calibration.choice) u)

variable {V : Type} [DecidableEq V]

theorem original_tables (I : Instance V) (B : Rat) :
    Data (inputLength I B) (tables I B (inputLength I B)) I B := by
  obtain ⟨a,b⟩ := input_size I B
  exact tables_data (a.mono (Nat.le_add_left ..)) (b.mono (Nat.le_add_left ..))
    (Nat.le_add_right ..)

theorem binary_selection :
    ∃ C d : Nat, ∀ (V : Type) [DecidableEq V] (I : Instance V) (s t : V) (B : Rat),
      let k := inputLength I B
      let z := select (tables I B k) k s t (finalists I s t)
      z.out = (approximate I s t B).out ∧ z.work ≤ C*(k+1)^d := by
  obtain ⟨C,d,w⟩ := Bivariate.uniform (f := finalTime) final_time_poly
  refine ⟨C,d,?_⟩
  intro V dec I s t B
  obtain ⟨e,c⟩ := (original_tables I B).finalists s t
  have l : (approximate I s t B).work ≤ totalCost Calibration.choice I.vertices.length :=
    execute_all_le _ I s t B
  have q := Nat.add_le_add_right
    (Nat.mul_le_mul_right (preferCost (inputLength I B)+6) l) 1
  exact ⟨e,Nat.le_trans c (Nat.le_trans q (w I.vertices.length (tally (numbers I B))))⟩

end Orienteering.Binary
