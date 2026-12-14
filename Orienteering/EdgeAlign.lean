import Orienteering.EdgeTable

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

variable {a x y u z : V} {b w : Wood V} {fs : List (Frame V)} {i j : Nat}
  {s : State V} {A : V → Bool} {lam err : Rat} {rows : V → List (Atom V)}

/-- Realize the earlier binary mergers in their original order. At a
merger use an edge of b between the two children whenever one exists.
Otherwise use the recorded edge. -/
def chooseLink (b : Wood V) (s : State V) (x y : V) : V × V :=
  ((oriented b).find? (fun e =>
    decide (s.rep e.1 = s.rep x ∧ s.rep e.2 = s.rep y))).getD (x,y)

theorem choose_spec (b : Wood V) (s : State V) (x y : V) :
    let e := chooseLink b s x y
    s.cell x e.1 ∧ s.cell y e.2 ∧
      (b.graph.edge e.1 e.2 ∨ (e = (x,y) ∧
        ∀ i j, s.cell x i → s.cell y j → ¬ b.graph.edge i j)) := by
  unfold chooseLink
  cases eq : (oriented b).find? (fun e =>
      decide (s.rep e.1 = s.rep x ∧ s.rep e.2 = s.rep y)) with
  | none =>
    refine ⟨rfl,rfl,.inr ⟨rfl,?_⟩⟩
    exact fun i j a c m => List.find?_eq_none.mp eq (i,j) ((oriented_iff ..).mpr m)
      (decide_eq_true ⟨a,c⟩)
  | some e =>
    obtain ⟨i,j⟩ := e
    have t := List.find?_some eq
    simp only [decide_eq_true_eq] at t
    exact ⟨t.1,t.2,.inl ((oriented_iff ..).mp (List.mem_of_find?_eq_some eq))⟩

def alternatives (b : Wood V) (fs : List (Frame V)) : Pairs V :=
  fs.filterMap fun f =>
    match f.move.2 with
    | .deactivate _ => none
    | .join x y => some (chooseLink b f.before x y)

def align (I : Instance V) (b : Wood V) (fs : List (Frame V)) :=
  scan I (empty V) (alternatives b fs)

theorem align_join (I : Instance V) (b : Wood V) (fs : List (Frame V))
    (s : State V) (t : Rat) (x y : V) :
    align I b (fs ++ [⟨s,t,.join x y⟩]) =
      add I (align I b fs) (chooseLink b s x y).1 (chooseLink b s x y).2 := by
  simp [align,alternatives,scan_append,scan]

theorem align_death (I : Instance V) (b : Wood V) (fs : List (Frame V))
    (s : State V) (t : Rat) (x : V) :
    align I b (fs ++ [⟨s,t,.deactivate x⟩]) = align I b fs := by
  simp [align,alternatives]

theorem align_rep (h : History I A lam fs s) (b : Wood V) :
    (align I b fs).name = s.rep := by
  induction h with
  | beginRun => rfl
  | @event fs s o prev ok ih =>
    obtain ⟨t,d⟩ := o
    cases d with
    | deactivate => rw [align_death,ih]; rfl
    | join x y =>
      have ne := (edge_time (chosen_link ok)).1
      have spec := choose_spec b s x y
      have a : s.rep (chooseLink b s x y).1 = s.rep x := spec.1
      have c : s.rep (chooseLink b s x y).2 = s.rep y := spec.2.1
      rw [align_join]
      simp only [add,ih,a,c,if_neg ne]
      rfl

theorem align_block (h : History I A lam fs s) (b : Wood V)
    {D : Region V} (d : Block fs s D) : Connected (align I b fs).graph full D := by
  induction h generalizing D with
  | beginRun =>
    rcases d with m | ⟨v,rfl⟩
    · simp [Before] at m
    exact singleton _ v
  | @event fs s o prev ok ih =>
    rcases d with old | ⟨v,rfl⟩
    · apply connected_more (ih ((before_next ..).mp old))
      obtain ⟨t,d⟩ := o
      cases d with
      | deactivate => rw [align_death]; exact fun _ _ e => e
      | join => rw [align_join]; exact fun _ _ e => retain _ _ _ e
    have valid := (valid_empty V).scan I (alternatives b (fs ++ [⟨s,o⟩]))
    have eq : (align I b (fs ++ [⟨s,o⟩])).part v = (step I s o).cell v := by
      unfold part State.cell
      rw [align_rep (.event prev ok)]
    rw [← eq]
    exact valid.connected _

end Wood

end Orienteering.Growth.Param
