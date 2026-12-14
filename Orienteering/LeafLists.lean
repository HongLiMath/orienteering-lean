import Orienteering.LeafTrack

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

def survivors (f : Wood V) (ps : List (V → Bool)) (xs : List V) :=
  sweep f.links ps xs xs.length

def plan (I : Instance V) (f : Wood V) (bs ps : List (V → Bool)) (xs : List V) :=
  removals I f bs ps xs xs.length

theorem survivors_ok (f : Wood V) (xs : List V) (h : Describes T ps) :
    Blocks T f.graph (members xs) (members (survivors f ps xs)) ∧
    Stable T f.graph (members (survivors f ps xs)) := sweep_spec f h (Nat.le_refl _)

theorem plan_ok (I : Instance V) (f : Wood V) (xs : List V) (h : Lists T bs ps) :
    Refined T f.graph (members xs) (members (survivors f ps xs)) (plan I f bs ps xs) ∧
    Stable T f.graph (members (survivors f ps xs)) :=
  ⟨refined I f h xs xs.length,(survivors_ok f xs h.2).2⟩

def protecting (ps : List (V → Bool)) (y : V) := ps.filter (fun b => !b y)

def avoiding (ps : List (V → Bool)) (xs : List V) :=
  ps.filter (fun b => !(xs.any b))

def exceptFor (I : Instance V) (ps : List (V → Bool)) (p : V → Bool) :=
  ps.filter (fun b => !allVertices I (fun z => b z == p z))

section
omit [DecidableEq V]

theorem Lists.select (h : Lists T bs ps) {P : Region V → Prop} {test : (V → Bool) → Bool}
    (eq : ∀ b, test b = true ↔ P (accepts b)) :
    Lists (Prune.select T P) bs (ps.filter test) := by
  refine ⟨h.1,?_⟩
  intro D
  change T.rule D ∧ P D ↔ _
  rw [h.2]
  constructor
  · rintro ⟨⟨b,m,rfl⟩,d⟩
    exact ⟨b,List.mem_filter.mpr ⟨m,(eq b).mpr d⟩,rfl⟩
  rintro ⟨b,m,rfl⟩
  obtain ⟨e,p⟩ := List.mem_filter.mp m
  exact ⟨⟨b,e,rfl⟩,(eq b).mp p⟩

theorem Lists.protectedBy (h : Lists T bs ps) (y : V) :
    Lists (protect T y) bs (protecting ps y) := by
  apply h.select
  intro b; simp [accepts]

theorem Lists.off (h : Lists T bs ps) (xs : List V) :
    Lists (Prune.off T (members xs)) bs (avoiding ps xs) := by
  apply h.select
  intro b
  simp only [Bool.not_eq_true',List.any_eq_false,accepts,Away,members]
  grind

theorem Lists.exceptFor (h : Lists T bs ps) (I : Instance V) (p : V → Bool) :
    Lists (Prune.select T (fun D => D ≠ accepts p)) bs (Wood.exceptFor I ps p) := by
  apply h.select
  intro b
  have eq : allVertices I (fun z => b z == p z) = true ↔ accepts b = accepts p := by
    simp only [all_iff,beq_iff_eq]
    refine ⟨fun f => by rw [show b = p from funext f],?_⟩
    intro e z
    have t := congrFun e z
    simp only [accepts] at t
    grind
  rw [Ne,← eq]
  cases allVertices I (fun z => b z == p z) <;> decide

end

end Wood

end Orienteering.Growth.Param
