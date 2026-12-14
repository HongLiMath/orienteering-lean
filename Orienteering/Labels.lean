import Orienteering.Rounding

/-! Local sufficient conditions for soundness of *all* runs, including
runs selected by maximization rather than the comparison argument. -/
namespace Orienteering

variable {V : Type} (I : Instance V) [DecidableEq V]

/-- Add two separately credited sets inside the visited set. -/
theorem disjoint_credit {xs ys zs : List V}
    (left : xs ⊆ zs) (right : ys ⊆ zs) (disj : ∀ v ∈ xs, v ∉ ys) :
    value I xs + value I ys ≤ value I zs := by
  unfold value
  generalize I.vertices = vs
  induction vs with
  | nil => simp only [collect]; grind
  | cons v vs ih =>
    have l : v ∈ xs → v ∈ zs := fun h => left h
    have r : v ∈ ys → v ∈ zs := fun h => right h
    have h := disj v
    have hn := I.positive v
    simp only [collect]
    split <;> split <;> split <;> grind

namespace DP

/-- At a state v, past v is a set containing all credits that could
already have been collected. This set may be larger than the set of
actually visited vertices. Only its intersection with the route is paid. -/
structure Labels (V : Type) where
  vertex : Nat → V
  past : Nat → List V

def eligible (l : Labels V) (a : V) (p : Entry V) : List V :=
  (route a (l.vertex p.node) p.path).filter (fun v => decide (v ∈ l.past p.node))

theorem mem_eligible (l : Labels V) (a v : V) (p : Entry V) :
    v ∈ eligible l a p ↔ v ∈ route a (l.vertex p.node) p.path ∧ v ∈ l.past p.node := by
  simp [eligible]

/-- The payload starts at the source vertex. The destination vertex
becomes the next source, or the prescribed final endpoint. Repeated
boundary vertices are harmless. -/
structure ArcData (l : Labels V) (a : V) (e : Arc V) (tail paid : List V) : Prop where
  path : e.emit = l.vertex e.src :: tail
  length : Orienteering.length I (l.vertex e.src) (l.vertex e.dst) tail
      + I.d a (l.vertex e.src) - I.d a (l.vertex e.dst) ≤ e.cost
  keep : l.past e.src ⊆ l.past e.dst
  fresh : ∀ v ∈ paid, v ∉ l.past e.src
  assign : paid ⊆ l.past e.dst
  visit : paid ⊆ route (l.vertex e.src) (l.vertex e.dst) tail
  credit : e.credit ≤ value I paid

/-- No condition in this record quantifies over full runs. -/
structure Labelled (a b : V) (g : Graph V) (l : Labels V) : Prop where
  first : l.vertex 0 = a
  last : l.vertex g.sink = b
  initial : g.initial ≤ value I (eligible l a (start g))
  nodes : ∀ e ∈ g.edges, e.dst ≤ g.sink
  scale : 0 ≤ g.unit
  rounding : ∀ e ∈ g.edges, RoundOK g.unit e
  arcs : ∀ e ∈ g.edges, ∃ tail paid, ArcData I l a e tail paid

theorem label_step {l : Labels V} {a : V} {p : Entry V} {e : Arc V}
    {tail paid : List V} (data : ArcData I l a e tail paid)
    (src : p.node = e.src)
    (val : p.credit ≤ value I (eligible l a p))
    (len : excess I a (l.vertex p.node) p.path ≤ p.cost) :
    (push p e).credit ≤ value I (eligible l a (push p e)) ∧
    excess I a (l.vertex (push p e).node) (push p e).path ≤ (push p e).cost := by
  have left : eligible l a p ⊆ eligible l a (push p e) := by
    intro v hv
    rw [mem_eligible, src] at hv
    rw [mem_eligible]
    refine ⟨?_, data.keep hv.2⟩
    have := hv.1
    simp only [route, push, data.path, List.mem_cons, List.mem_append] at this ⊢
    grind
  have right : paid ⊆ eligible l a (push p e) := by
    intro v hv
    rw [mem_eligible]
    refine ⟨?_, data.assign hv⟩
    have := data.visit hv
    simp only [route, push, data.path, List.mem_cons, List.mem_append] at this ⊢
    grind
  have disjoint : ∀ v ∈ eligible l a p, v ∉ paid := by
    intro v hv hp
    rw [mem_eligible, src] at hv
    exact data.fresh v hp hv.2
  constructor
  · have bound := disjoint_credit I left right disjoint
    have hw := data.credit
    change p.credit + e.credit ≤ _
    grind
  · simp only [excess, push, data.path, join_length]
    rw [excess, src] at len
    have := data.length
    grind

theorem Labelled.sound {a b : V} {g : Graph V} {l : Labels V}
    (lab : Labelled I a b g l) : Sound I a b g := by
  have inv : ∀ {es p}, Run g es p → es ⊆ g.edges →
      p.credit ≤ value I (eligible l a p) ∧ excess I a (l.vertex p.node) p.path ≤ p.cost := by
    intro es p hr
    induction hr with
    | init =>
      intro _
      refine ⟨lab.initial, ?_⟩
      simp only [start, lab.first, excess, length]
      grind
    | skip e _ ih =>
      intro h
      exact ih (fun _ hx => h (.tail e hx))
    | @take es p e _ src ih =>
      intro h
      obtain ⟨tail, paid, data⟩ := lab.arcs e (h (.head _))
      obtain ⟨hv, hl⟩ := ih (fun _ hx => h (.tail e hx))
      exact label_step I data src hv hl
  refine ⟨lab.nodes, lab.scale, lab.rounding, ?_⟩
  intro p hr hend
  obtain ⟨hv,hl⟩ := inv hr (fun _ h => h)
  rw [hend, lab.last] at hl
  refine ⟨Rat.le_trans hv ?_, hl⟩
  apply value_mono
  intro v h
  rw [mem_eligible, hend, lab.last] at h
  exact h.1

end DP
end Orienteering
