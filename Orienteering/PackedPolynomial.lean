import Orienteering.PackedBound

namespace Orienteering.DP.Packed
open Growth.Meter
variable {V : Type} [DecidableEq V] {a b : V} {n m : Nat} {I : Instance V} {g : Graph V}

open Program Poly
variable {f : Nat → Nat}

theorem push_poly : Poly pushBound := by
  have l := (constant 1).plus ((input.plus input).times (input.plus (constant 6)))
  exact (l.plus input).plus (constant 10)

theorem limit_poly (h : Poly f) : Poly (fun n => limit n (f n)) := by
  have first := (constant 1).plus (h.times (push_poly.plus (constant 4)))
  have last := (constant 1).plus (h.times ((constant 5).plus ((h.plus h).times (constant 8))))
  exact (((((constant 1).plus first).plus last).plus h).plus ((constant 10).times h)).plus
    (constant 12)

theorem per_poly (h : Poly f) : Poly (fun n => perGraph n (n+1) (f n)) := by
  have k : Poly (fun n => cellBound (n+1) (f n)) :=
    ((succ.plus h).plus (constant 1)).times cols
  have p : Poly (fun n => passBound (n+1) (f n)) := by
    have l := succ.plus (constant 1)
    exact (succ.times (l.times l)).plus (((constant 2).times succ).times h)
  have s := (constant 1).plus (p.times (limit_poly k))
  have last := (constant 1).plus (cols.times ((constant 5).plus (k.times (constant 8))))
  have schemaPoly := ((s.plus last).plus ((constant 10).times cols)).plus (constant 6)
  exact ((schemaPoly.plus ((p.times input).times (input.plus (constant 6)))).plus cols).plus
    (constant 4)

def bound (f : Nat → Nat) (N : Nat) :=
  N*2*(1+graphCount N*perGraph N (N+1) (f N))

theorem bound_poly (h : Poly f) : Poly (bound f) :=
  (input.times (constant 2)).times ((constant 1).plus (graphs.times (per_poly h)))

def tableWork (I : Instance V) (D : Builder V) (a b : V) :=
  Growth.Param.visits (fun z : V × V =>
    (preprocessed z.1 z.2 (family I D (Grid.size I) z.1 z.2)).work) (queries I a b)

theorem table_le (I : Instance V) (D : Builder V) (a b : V)
    (size : Counts I D (f I.vertices.length)) :
    tableWork I D a b ≤ bound f I.vertices.length := by
  refine Nat.le_trans (Growth.Param.visits_bound ?_) (Nat.mul_le_mul_right _ (queries_le I a b))
  intro z mem
  apply many I D (Nat.le_refl _) size
  obtain ⟨v,hv,hz⟩ := List.mem_flatMap.mp mem
  obtain ⟨vx,vy⟩ := of_decide_eq_true (List.mem_filter.mp hv).2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl
  · exact vx.symm
  exact vy

end Orienteering.DP.Packed
