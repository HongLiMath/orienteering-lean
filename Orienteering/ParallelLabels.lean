import Orienteering.ParallelNetwork

namespace Orienteering.Program.Parallel

open DP
variable {V : Type} {I : Instance V} {a b : V} {f : Nat → Nat}
    {s : Slot V} {e : Arc V} {l : Line V} {lam δ q x fee R : Rat}
    {slots : List (Slot V)} {z : Stage V} {ss : List (Stage V)}
    {N M : Network V} {i j n : Nat}

variable [DecidableEq V] {p r u : Labels V}

structure Ends (I : Instance V) (a b : V) (N : Network V) (p : Labels V) : Prop where
  valid : Valid I a b N p
  pos : 0 < N.sink
  start : p.past 0 = []
  stop : p.past N.sink = I.vertices

def labels (I : Instance V) (a b : V) (p r : Labels V) (t : Nat) : Labels V :=
  ⟨decode a b p.vertex r.vertex t,decode [] I.vertices p.past r.past t⟩

theorem lifted (h : Valid I a b N p)
    (eq : ∀ j, u.vertex (f j) = p.vertex j) (past : ∀ j, u.past (f j) = p.past j)
    (m : e ∈ N.arcs) : ∃ tail paid, ArcData I u a (arc f e) tail paid := by
  obtain ⟨tail,paid,g⟩ := h.arcs e m
  refine ⟨tail,paid,?_⟩
  constructor <;> simp only [arc,eq,past] <;>
    first | exact g.path | exact g.length | exact g.keep | exact g.fresh |
      exact g.assign | exact g.visit | exact g.credit

theorem together (l : Ends I a b N p) (h : Ends I a b M r) :
    Ends I a b (combine N M) (labels I a b p r (finish N M)) := by
  let t := finish N M
  have pos : 0 < t := by unfold t finish; omega
  have stop : (combine N M).sink = t := rfl
  refine ⟨⟨rfl,?_,?_,?_⟩,pos,rfl,?_⟩
  · rw [stop]; simp [labels,decode,Nat.ne_of_gt pos,show finish N M = t from rfl]
  · intro e m
    rw [stop]
    rcases List.mem_append.mp m with left|right
    · obtain ⟨e,me,rfl⟩ := List.mem_map.mp left
      have bound := l.valid.nodes _ me
      change index 1 N.sink t e.dst ≤ t
      unfold index t finish
      split <;> (try split) <;> omega
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp right
    have bound := h.valid.nodes _ me
    change index 2 M.sink t e.dst ≤ t
    unfold index t finish
    split <;> (try split) <;> omega
  · intro e m
    rcases List.mem_append.mp m with left|right
    · obtain ⟨e,me,rfl⟩ := List.mem_map.mp left
      exact lifted l.valid (decode_left l.valid.first l.valid.last)
        (decode_left l.start l.stop) me
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp right
    exact lifted h.valid (decode_right h.valid.first h.valid.last)
      (decode_right h.start h.stop) me
  rw [stop]; simp [labels,decode,Nat.ne_of_gt pos,show finish N M = t from rfl]

end Orienteering.Program.Parallel
