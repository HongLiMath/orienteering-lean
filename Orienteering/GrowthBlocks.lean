import Orienteering.GrowthRun
import Orienteering.Rank
import Orienteering.Pruning

namespace Orienteering.Growth
open Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {s : State V} {A : V → Bool}
  {t lam : Rat} {x y : V} {o : Offer V}

variable {fs : List (Frame V)} {D B : Region V}


def Before (fs : List (Frame V)) (D : Region V) :=
  ∃ f ∈ fs, ∃ v, D = f.before.cell v

def Block (fs : List (Frame V)) (s : State V) (D : Region V) :=
  Before fs D ∨ ∃ x, D = s.cell x

def Rule (fs : List (Frame V)) (D : Region V) :=
  ∃ f ∈ fs, ∃ x, f.move.2 = .deactivate x ∧ D = f.before.cell x

omit [DecidableEq V] in
theorem before_next (fs : List (Frame V)) (s : State V) (o : Offer V) (D : Region V) :
    Before (fs ++ [⟨s,o⟩]) D ↔ Block fs s D := by
  simp only [Before,Block,List.mem_append,List.mem_singleton]
  grind

omit [DecidableEq V] in
theorem rule_next (fs : List (Frame V)) (s : State V) (o : Offer V) (D : Region V) :
    Rule (fs ++ [⟨s,o⟩]) D ↔ Rule fs D ∨ ∃ x, o.2 = .deactivate x ∧ D = s.cell x := by
  simp only [Rule,List.mem_append,List.mem_singleton]
  grind

omit [DecidableEq V] in
theorem block_old {u : State V} (o : Offer V) (b : Block fs s D) :
    Block (fs ++ [⟨s,o⟩]) u D := .inl ((before_next ..).mpr b)

omit [DecidableEq V] in
theorem current (fs : List (Frame V)) (s : State V) (x : V) : Block fs s (s.cell x) :=
  .inr ⟨_,rfl⟩

theorem cell_step (I : Instance V) (s : State V) (o : Offer V) (v : V) :
    Sub (s.cell v) ((step I s o).cell v) :=
  fun _ h => coarser _ _ _ h

theorem cell_join (I : Instance V) (s : State V) (t : Rat) (x y : V) :
    (step I s (t,.join x y)).cell x = Prune.merge (s.cell x) (s.cell y) := by
  funext z
  apply propext
  change (s.advance I t |>.merge I x y).rep z = (s.advance I t |>.merge I x y).rep x ↔ _
  rw [joined]
  simp [State.advance,Prune.merge,State.cell]
  grind

theorem cell_kinds (I : Instance V) (s : State V) (o : Offer V) (v : V) :
    (step I s o).cell v = s.cell v ∨ ∃ x y, o.2 = .join x y ∧
      (step I s o).cell v = Prune.merge (s.cell x) (s.cell y) := by
  obtain ⟨t,k⟩ := o
  cases k with
  | deactivate => exact .inl rfl
  | join x y =>
    by_cases b : s.rep v = s.rep x ∨ s.rep v = s.rep y
    · refine .inr ⟨x,y,rfl,?_⟩
      rw [← cell_join I s t x y]
      have e : (step I s (t,.join x y)).rep v = (step I s (t,.join x y)).rep x := by
        apply (joined ..).mpr
        change s.rep v = s.rep x ∨ _ ∨ (s.rep v = s.rep y ∧ s.rep x = s.rep x)
        grind
      unfold State.cell
      rw [e]
    · left
      funext z
      apply propext
      change (s.advance I t |>.merge I x y).rep z = (s.advance I t |>.merge I x y).rep v ↔ _
      rw [joined]
      simp only [State.advance,State.cell]
      grind

theorem History.contained (h : History I A lam fs s) (b : Block fs s D) {u : V} (du : D u) :
    Sub D (s.cell u) := by
  induction h with
  | beginRun =>
    rcases b with e | ⟨v,rfl⟩
    · simp [Before] at e
    · exact fun _ hz => Eq.trans hz (Eq.symm du)
  | @event fs s o prev ok ih =>
    rcases b with e | ⟨v,rfl⟩
    · exact fun z dz => coarser I s o (ih ((before_next ..).mp e) dz)
    · exact fun _ hz => Eq.trans hz (Eq.symm du)

theorem History.nested (h : History I A lam fs s) (b : Block fs s B) (d : Block fs s D) :
    Sub B D ∨ Sub D B ∨ Away B D := by
  by_cases apart : Away B D
  · exact .inr (.inr apart)
  have common : ∃ x, B x ∧ D x := by
    apply Classical.byContradiction
    exact fun no => apart (fun x u v => no ⟨x,u,v⟩)
  obtain ⟨u,bu,du⟩ := common
  clear apart
  have left (ts : List (Frame V)) (q : State V) (e : History I A lam ts q)
      {X Y : Region V} (bx : Block ts q X) (xu : X u) (yu : Y u) (v : V) (eq : Y = q.cell v) :
      Sub X Y := by
    subst Y
    exact fun _ hx => Eq.trans (e.contained bx xu hx) yu
  induction h with
  | beginRun pos =>
    rcases d with m | ⟨v,e⟩
    · simp [Before] at m
    exact .inl (left _ _ (.beginRun pos) b bu du v e)
  | event prev ok ih =>
    rcases b with mb | ⟨v,e⟩
    · rcases d with md | ⟨v,e⟩
      · exact ih ((before_next ..).mp mb) ((before_next ..).mp md)
      exact .inl (left _ _ (.event prev ok) (.inl mb) bu du v e)
    exact .inr (.inl (left _ _ (.event prev ok) d du bu v e))

omit [DecidableEq V] in
theorem binary_more {H K : Region V → Prop} (b : Binary H D) (incl : ∀ X, H X → K X) :
    Binary K D := by
  induction b with
  | tip one => exact .tip one
  | fork a b sep eq _ _ l r => exact .fork (incl _ a) (incl _ b) sep eq l r

theorem History.binary (h : History I A lam fs s) (b : Block fs s D) :
    Binary (Block fs s) D := by
  induction h generalizing D with
  | beginRun =>
    rcases b with m | ⟨v,rfl⟩
    · simp [Before] at m
    exact .tip (fun _ _ a b => Eq.trans a (Eq.symm b))
  | @event fs s o prev ok ih =>
    have old {X} (bx : Block fs s X) : Binary (Block (fs ++ [⟨s,o⟩]) (step I s o)) X :=
      binary_more (ih bx) (fun _ m => block_old _ m)
    rcases b with m | ⟨v,rfl⟩
    · exact old ((before_next ..).mp m)
    rcases cell_kinds I s o v with eq | ⟨x,y,e,eq⟩
    · rw [eq]; exact old (current ..)
    rw [eq]
    obtain ⟨t,move⟩ := o
    cases e
    have ne := (edge_time (chosen_link ok)).1
    have sep : Away (s.cell x) (s.cell y) := fun _ a b => ne (Eq.trans (Eq.symm a) b)
    exact .fork (block_old _ (current ..)) (block_old _ (current ..)) sep
      (fun _ => Iff.rfl) (old (current ..)) (old (current ..))

def History.hierarchy (h : History I A lam fs s) : Hierarchy V where
  block := Block fs s
  rule := Rule fs
  member := by
    rintro D ⟨f,m,v,_,eq⟩
    exact .inl ⟨f,m,v,eq⟩
  nested := h.nested
  refine := h.binary

theorem History.safe (h : History I A lam fs s) (fixed : A x = true) :
    Safe h.hierarchy x := by
  change ∀ ⦃D⦄, Rule fs D → ¬ D x
  induction h with
  | beginRun => simp [Rule]
  | @event fs s o prev ok ih =>
    intro D d
    rcases (rule_next ..).mp d with hd | ⟨z,e,rfl⟩
    · exact ih hd
    obtain ⟨t,move⟩ := o
    cases e
    have finite := (chosen_expiry ok).2.1
    intro eq
    have marked := (prev.sound.marked z).mpr ⟨x,fixed,eq⟩
    rw [finite] at marked
    contradiction

end Orienteering.Growth
