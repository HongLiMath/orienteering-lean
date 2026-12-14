import Orienteering.HybridPrune

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

def Lists (T : Hierarchy V) (bs ps : List (V → Bool)) :=
  (∀ D, T.block D ↔ ∃ b ∈ bs, D = accepts b) ∧ Describes T ps

def allVertices (I : Instance V) (p : V → Bool) := I.vertices.all p

def every (xs : List V) (p : V → Bool) := xs.all p

def included (I : Instance V) (a b : V → Bool) :=
  allVertices I (fun v => !a v || b v)

def disjoint (I : Instance V) (a b : V → Bool) :=
  allVertices I (fun v => !a v || !b v)

def proper (xs : List V) (a b : V → Bool) :=
  xs.any (fun v => a v && !b v)

section
omit [DecidableEq V]

@[simp] theorem all_iff (I : Instance V) (p : V → Bool) :
    allVertices I p = true ↔ ∀ v, p v = true := by
  simp [allVertices,List.all_eq_true,I.complete]

@[simp] theorem every_iff (xs : List V) (p : V → Bool) :
    every xs p = true ↔ ∀ v, members xs v → p v = true := by
  simp [every,List.all_eq_true,members]

theorem included_iff : included I p r = true ↔ Prune.Sub (accepts p) (accepts r) := by
  simp only [included,all_iff,Bool.or_eq_true,Bool.not_eq_true',Prune.Sub,accepts]
  grind

theorem disjoint_iff : disjoint I p r = true ↔ Away (accepts p) (accepts r) := by
  simp only [disjoint,all_iff,Bool.or_eq_true,Bool.not_eq_true',Away,accepts]
  grind

theorem proper_iff : proper xs p r = true ↔
    ∃ v, members xs v ∧ accepts p v ∧ ¬ accepts r v := by
  simp [proper,List.any_eq_true,members,accepts]

end

def testSpan (bs : List (V → Bool)) (xs : List V) (p r : V → Bool) :=
  bs.all fun b =>
    every xs fun u => every xs fun w => every xs fun z =>
      decide (r u = true → b u = true → p w = true → ¬ r w = true → b w = true →
        p z = true → b z = true)

omit [DecidableEq V] in
theorem span_iff (h : Lists T bs ps) :
    testSpan bs xs p r = true ↔ Spans T (members xs) (accepts p) (accepts r) := by
  simp only [testSpan,List.all_eq_true,every_iff,decide_eq_true_eq]
  constructor
  · intro has D u w d m ru du n pw rw dw z g
    obtain ⟨b,e,rfl⟩ := (h.1 _).mp d
    exact has b e u m w n z g.1 ru du pw rw dw g.2
  · intro ok b e u m w n z g ru du pw rw dw pz
    exact ok ((h.1 _).mpr ⟨b,e,rfl⟩) m ru du n pw rw dw ⟨g,pz⟩

def isRule (I : Instance V) (ps : List (V → Bool)) (p : V → Bool) :=
  ps.any (fun b => allVertices I (fun v => b v == p v))

omit [DecidableEq V] in
theorem isRule_iff (h : Describes T ps) : isRule I ps p = true ↔ T.rule (accepts p) := by
  rw [h]
  simp only [isRule,List.any_eq_true,all_iff,beq_iff_eq]
  constructor
  · rintro ⟨b,m,eq⟩
    exact ⟨b,m,by rw [show b = p from funext eq]⟩
  rintro ⟨b,m,e⟩
  refine ⟨b,m,fun v => ?_⟩
  have t := congrFun e v
  simp only [accepts] at t
  grind

end Wood

end Orienteering.Growth.Param
