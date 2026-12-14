import Orienteering.GrowthLedger

namespace Orienteering.Growth
open Prune DP
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {fs : List (Frame V)} {D B : Region V}


open Prune.Path Classical
noncomputable section

def atPoint (x : V) (D : Region V) : Rat := if D x then 1 else 0
def across (x y : V) (D : Region V) : Rat := indicator D (x,y)

theorem vertex_period (a : Sound I A s) (t : Rat) (x : V) :
    period s t (atPoint x) = s.increase t x := by
  have unit := single_sum a.nodup (s.rep x) (s.increase t)
  rw [if_pos (a.listed x)] at unit
  have eq : s.increase t (s.rep x) = s.increase t x := by
    simp only [State.increase]
    have e : s.active (s.rep x) ↔ s.active x := by
      unfold State.active
      rw [a.root _ (a.listed x)]
    split <;> split <;> grind
  rw [eq] at unit
  refine Eq.trans (congr_total s.roots ?_) unit
  intro r m
  simp only [atPoint,State.cell,a.root _ m]
  split <;> split <;> grind

theorem edge_period (a : Sound I A s) (t : Rat) (x y : V) :
    period s t (across x y) =
      if s.rep x = s.rep y then 0 else s.increase t x + s.increase t y := by
  split
  · next eq =>
    refine Eq.trans (congr_total _ ?_) (sum_zero _)
    intro r _
    simp [across,indicator,State.cell,eq,Rat.zero_mul]
  · next ne =>
    rw [← vertex_period a t x,← vertex_period a t y]
    unfold period
    rw [← Prune.Path.add_sum]
    apply congr_total
    intro r _
    simp only [across,indicator,atPoint,State.cell]
    split <;> split <;> split <;> grind

theorem History.vertex_price (h : History I A lam fs s) (x : V) :
    prices fs (atPoint x) = s.age x := by
  induction h with
  | beginRun => rfl
  | event prev ok ih =>
    rw [prices_next,ih,vertex_period prev.sound,age_step]

theorem History.open_edge (h : History I A lam fs s) (sep : s.rep x ≠ s.rep y) :
    prices fs (across x y) = s.age x + s.age y := by
  induction h with
  | beginRun => exact (Rat.zero_add _).symm
  | @event fs s o prev ok ih =>
    have old : s.rep x ≠ s.rep y := fun e => sep (coarser I s o e)
    rw [prices_next,ih old,edge_period prev.sound,if_neg old,age_step,age_step]
    grind

theorem History.feasible (h : History I A lam fs s) (x y : V) :
    prices fs (across x y) ≤ I.d x y := by
  induction h with
  | beginRun => exact I.nonneg x y
  | @event fs s o prev ok ih =>
    rw [prices_next,edge_period prev.sound]
    split
    · rw [Rat.add_zero]; exact ih
    · next sep =>
      rw [prev.open_edge sep]
      have bound := admissible prev.sound ok sep
      unfold State.gap at bound
      grind

theorem new_tight (prev : History I A lam fs s) (ok : next I s = some (t,.join x y)) :
    prices (fs ++ [⟨s,t,.join x y⟩]) (across x y) = I.d x y := by
  obtain ⟨sep,eq,_⟩ := edge_time (chosen_link ok)
  rw [prices_next,edge_period prev.sound,if_neg sep,prev.open_edge sep]
  unfold State.gap at eq
  grind

omit [DecidableEq V] in
theorem across_symm (x y : V) : across x y = across y x := by
  funext D
  simp only [across,indicator]
  split <;> split <;> grind

theorem History.tight (h : History I A lam fs s) (e : (graph fs).edge x y) :
    prices fs (across x y) = I.d x y := by
  induction h with
  | beginRun => simp [graph,links] at e
  | @event fs s o prev ok ih =>
    have old (he : (graph fs).edge x y) :
        prices (fs ++ [⟨s,o⟩]) (across x y) = I.d x y := by
      rw [prices_next,ih he,edge_period prev.sound,if_pos (prev.internal_edge he),Rat.add_zero]
    obtain ⟨t,m⟩ := o
    cases m with
    | deactivate => rw [graph_expiry] at e; exact old e
    | join i j =>
      rcases (graph_next ..).mp e with he | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact old he
      · exact new_tight prev ok
      · rw [across_symm,I.symm]
        exact new_tight prev ok

variable {rows : V → List (Atom V)}

theorem Ledger.load_eq (l : Ledger I A lam fs s rows) (x y : V) :
    load (I.vertices.flatMap rows) (x,y) = prices fs (across x y) :=
  l.measure (across x y)

theorem Ledger.at_eq (l : Ledger I A lam fs s rows) (h : History I A lam fs s) (x : V) :
    total (atVertex x) (I.vertices.flatMap rows) = s.age x := by
  rw [← h.vertex_price,← l.measure]
  apply congr_total
  intro u _
  simp only [atVertex,atPoint]
  split <;> grind

theorem Ledger.endpoints (l : Ledger I A lam fs s rows) (h : History I A lam fs s)
    (dx : D x) (dy : D y) :
    EndTimes I rows D (prices fs (across x y)) (time fs) 0 := by
  refine ⟨x,y,dx,dy,(l.measure (across x y)).symm,?_,?_⟩
  · rw [l.at_eq h,Rat.add_zero]; exact h.age_le _
  · rw [l.at_eq h,Rat.add_zero]; exact h.age_le _

omit [DecidableEq V] in
theorem steps_length (I : Instance V) (x y : V) (xs : List V) :
    total (fun e => I.d e.1 e.2) (steps x y xs) = length I x y xs := by
  induction xs generalizing x with
  | nil => simp [steps,length,total,Rat.add_zero]
  | cons z zs ih => rw [steps,total,ih,length]

theorem Ledger.comparison (l : Ledger I A lam fs s rows) (h : History I A lam fs s)
    (x y : V) (xs : List V) {es : Pairs V} (sub : es.Sublist (steps x y xs)) :
    let ds := I.vertices.flatMap rows
    let X := vertices x y xs
    Computed I rows X (length I x y xs) (total (common X) ds) (prices fs (across x y))
      (slack I.d ds x y xs) (inside I.d ds es) := by
  refine ⟨I.d,x,y,xs,es,rfl,sub,?_,(steps_length ..).symm,rfl,(l.measure (across x y)).symm,rfl,rfl⟩
  rintro ⟨u,v⟩ _
  rw [l.load_eq]
  exact h.feasible u v

end

end Orienteering.Growth
