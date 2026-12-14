import Orienteering.BitsSchedule

namespace Orienteering.Bits

open Refine Growth Growth.Completion.Restricted.Series.Loops
open Discount.Carve.Band.Boundary
variable {V : Type} {I : Instance V} {x y a : V} {b n k j l m c : Nat} {R t g : Rat}

open DP Growth.Param Discount Growth.Completion.Restricted.Series.Loops.Regions
open Regions.Search Regions.Search.Evaluation
variable [DecidableEq V] {β ρ η L s r : Rat} {d : Parameters} {u : Query V}
  {w : Guess V} {N M i p G : Nat}

omit [DecidableEq V] in
theorem group_length {vs : List (Group V)} {q : Group V} (m : q ∈ vs) :
    q.qs.length ≤ (vs.flatMap Group.qs).length := by
  induction vs with
  | nil => contradiction
  | cons z vs ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp m with rfl | mem
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih mem) (Nat.le_add_left ..)

/-- Exactly the groups and the parameters passed from requestMotion
through changeLayout and moveGroups to the individual flow computations. -/
def requestSize (B : Nat) (d : Parameters) (u : Query V) (L t : Rat) :=
  letI := u.task.eq
  ∀ q ∈ u.layout.groups,
    zoneBound B u.task.data u.task.keep L q.zone q.qs u.n (Evaluation.tasks d)
      u.precision (areaTest d) t

def requestBits (d : Parameters) (N b l : Nat) :=
  joint N (N+1) (Evaluation.tasks d) (Carve.Precision.rounds N (countAt d N))
    (order d N) (bookBits d N b l)

theorem Raw.request (h : Raw b I) (d : Parameters) (a y : V) (t : Size l g)
    (ρ : Rat) (nn : 0 ≤ β) (mem : u ∈ (build d I a y g β ρ nn).queries)
    (pair : (s,r) ∈ neighbors (build d I a y g β ρ nn).grid) :
    let B := requestBits d I.vertices.length b l
    let lim := (build d I a y g β ρ nn).limit
    requestSize B d u lim s ∧ requestSize B d u lim r := by
  letI := u.task.eq
  have sh := shape d I a y g ρ nn mem
  have hi : u.task.data.vertices.length ≤ u.n := by rw [sh.size,sh.rows]; omega
  have a₀ := (h.query d a y g ρ nn mem).mono
    (Nat.le_add_right _ (scheduleBits d I.vertices.length l))
  obtain ⟨jobs,limit,mesh⟩ := h.book d a y t ρ nn
  have ord := batch_order d I a y g ρ nn
  have z (q : Group u.task.U) (m : q ∈ u.layout.groups) :=
    adjacent_flows jobs ord limit mesh pair a₀ u.task.keep q.zone hi
      (Nat.le_trans (group_length m) sh.units) u.precision (areaTest d)
  have eq : joint u.task.data.vertices.length u.n (Evaluation.tasks d) u.precision
      (order d I.vertices.length) (bookBits d I.vertices.length b l) ≤
      requestBits d I.vertices.length b l := by
    rw [sh.size,sh.rows,sh.rounds]
    exact Nat.le_refl _
  exact ⟨fun q m => FlowTrace.bound (z q m).1 eq,fun q m => FlowTrace.bound (z q m).2 eq⟩

end Orienteering.Bits
