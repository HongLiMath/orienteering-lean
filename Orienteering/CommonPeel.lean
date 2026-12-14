import Orienteering.CommonCost

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}

variable {l r limit : Rat} {js : List Job} {H : Region V → Prop}
  {bs ps : List (V → Bool)} {p : V → Bool} {D B : Region V}

variable {us : V → List (Atom V)} {y : V}

def historyTree (fs : List (Frame V)) (s : State V) : Wood V := ⟨s.rep,links fs⟩

def extendedScore (I : Instance V) (fs : List (Frame V)) (s : State V)
    (ps : List (V → Bool)) :=
  Wood.score I (historyTree fs s) (candidates fs ++ ps)

def largerSet (I : Instance V) (fs : List (Frame V)) (s : State V)
    (ps : List (V → Bool)) (p : V → Bool) :=
  Wood.survivors (historyTree fs s) (Wood.exceptFor I (candidates fs ++ ps) p) I.vertices

def removeOrder (I : Instance V) (fs : List (Frame V)) (s : State V)
    (ps : List (V → Bool)) (p : V → Bool) :=
  Wood.restore I (historyTree fs s) (blockList I fs s) (candidates fs ++ ps) I.vertices p

def removeMenu (I : Instance V) (fs : List (Frame V)) (s : State V)
    (ps : List (V → Bool)) (p : V → Bool) (a x y : V) (i j : Nat) :=
  Wood.menu I (historyTree fs s) a x y i j (largerSet I fs s ps p) (removeOrder I fs s ps p)

def release (I : Instance V) (fs : List (Frame V)) (s : State V) (a x y : V)
    (i j : Nat) : List (V → Bool) → List (Arc V)
  | [] => []
  | p :: ps => removeMenu I fs s (p :: ps) p a x y i j ++ release I fs s a x y i j ps

namespace Addition
variable (u : Addition I A l r η fs s us ps)

theorem removal (fixed : A x = true) (p : V → Bool) :
    let f := historyTree fs s
    let M := members (largerSet I fs s ps p)
    let K := Wood.pruneTree I (candidates fs ++ ps) f
    Blocks u.hierarchy f.graph full M ∧
      Wood.Order (Charged u.hierarchy f.graph f.graph M) M K (removeOrder I fs s ps p) := by
  let f := historyTree fs s
  have d := (u.lists.exceptFor I p).2
  have b := (Wood.pruneTree_spec I f d).1
  refine ⟨b.extend (.stop _),Wood.rule_order (f := f) I u.lists p (u.safe fixed)
    (I.complete x) ?_ ?_ ?_⟩
  · rw [members_all]; exact u.history.forest
  · rw [members_all]; exact u.whole
  rw [members_all]; exact u.compatible

/-- Duplicate masks are allowed. Temporarily omitting every copy is
safe because the desired next tree survives in the larger one. -/
theorem tail_le (a : Addition I A l r η fs s us (p :: ps)) (fixed : A x = true) :
    extendedScore I fs s ps ≤ value I (largerSet I fs s (p :: ps) p) := by
  let f := historyTree fs s
  have v := a.restrict (qs := ps) (fun _ m => .tail _ m)
  obtain ⟨target,stable⟩ := Wood.pruneTree_spec I f v.lists.2
  have big := (Wood.pruneTree_spec I f (a.lists.exceptFor I p).2).1
  have fewer : ∀ ⦃D⦄, (select a.hierarchy (fun B => B ≠ accepts p)).rule D →
      v.hierarchy.rule D := by
    rintro D ⟨old | ⟨q,m,eq⟩,diff⟩
    · exact Or.inl old
    rcases List.mem_cons.mp m with same | t
    · subst q; contradiction
    exact Or.inr ⟨q,t,eq⟩
  have inc := (more_rules big fewer).preserve target.sub (target.root (v.safe fixed) trivial)
    (v.safe fixed) (target.connected v.whole) stable (fun _ _ _ _ e => e)
  rw [extendedScore,Wood.score_eq,Strip.same_value]
  exact rewardSet_mono I inc

end Addition

end Orienteering.Growth.Param
