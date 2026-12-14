import Orienteering.CommonCover

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}

variable {l r limit : Rat} {js : List Job} {H : Region V → Prop}
  {bs ps : List (V → Bool)} {p : V → Bool} {D B : Region V}

def changeRules (T : Hierarchy V) (K : Region V → Prop) (ok : ∀ ⦃D⦄, K D → T.block D) :
    Hierarchy V where
  block := T.block
  rule := K
  member := fun h => ok h
  nested := T.nested
  refine := T.refine

def commonHierarchy (h : History I A l fs s) (gs : List (Frame V)) (q : State V) :=
  changeRules h.hierarchy (pieces fs gs (joint fs s gs q))
    (fun _ p => (piece_member p).1)

theorem common_description (h : History I A l fs s) (g : History I A r gs q) :
    Wood.Lists (commonHierarchy h gs q) (blockList I fs s) (commonRules I fs s gs q) :=
  ⟨(blockList_ok h).1,commonRules_ok h g⟩

def withOld (T : Hierarchy V) (K : Region V → Prop) (ok : ∀ ⦃D⦄, K D → T.block D) :=
  changeRules T (fun D => T.rule D ∨ K D) (fun _ p => p.elim (fun d => T.member d) (fun d => ok d))

section
omit [DecidableEq V]
variable {T R : Hierarchy V} {E : Prune.Graph V} {U F : Region V}

theorem more_rules (run : Blocks T E U F) (more : ∀ ⦃D⦄, T.rule D → R.rule D) :
    Blocks R E U F := by
  induction run with
  | stop => exact .stop _
  | cut d e _ ih => exact .cut (more d) e ih

/-- An old pendant rule covered by connected common pieces would expose
a pendant common piece. Thus restoring every old rule changes nothing
once pruning by the common pieces has finished. -/
theorem extra_stable (I : Instance V) (tree : Forest E U) (conn : Connected E U full)
    (blocks : ∀ ⦃D⦄, T.rule D → Connected E U D)
    (run : Blocks T E U F) (stable : Stable T E F)
    (cover : ∀ ⦃B v⦄, R.rule B → B v → ∃ D, T.rule D ∧ D v ∧ Prune.Sub D B) :
    Stable R E F := by
  intro B b e
  have inside : CoveredInside T F B := by
    intro v _ bv
    obtain ⟨D,d,dv,sub⟩ := cover b bv
    exact ⟨D,d,dv,fun _ t => sub t.2⟩
  obtain ⟨D,d,leaf⟩ := covered_leaf I.vertices I.complete (tree.restrict run.sub)
    (run.connected conn) (fun _ d => run.connected (blocks d)) e inside
  exact stable d leaf

end

theorem common_pruning (h : History I A l fs s) (g : History I A r gs q)
    (fixed : A x = true) (whole : Connected (graph fs) full full) :
    let f : Wood V := ⟨s.rep,links fs⟩
    let ps := commonRules I fs s gs q
    Wood.pruneTree I ps f = Wood.pruneTree I (candidates fs ++ ps) f := by
  let f : Wood V := ⟨s.rep,links fs⟩
  let ps := commonRules I fs s gs q
  let T := commonHierarchy h gs q
  let R := withOld T (Rule fs) (fun _ d => h.hierarchy.member d)
  have rules : Wood.Describes T ps := commonRules_ok h g
  have union : Wood.Describes R (candidates fs ++ ps) := by
    intro D
    change T.rule D ∨ Rule fs D ↔ _
    rw [rules,rules_iff]
    simp only [List.mem_append]
    grind
  obtain ⟨a,b⟩ := Wood.pruneTree_spec I f rules
  obtain ⟨c,d⟩ := Wood.pruneTree_spec I f union
  have safe : Safe R x := fun _ p => p.elim (fun e => piece_safe h g fixed e) (fun e => h.safe fixed e)
  refine (more_rules (R := R) a (fun _ e => .inl e)).unique c whole trivial safe ?_ d
  apply extra_stable I h.forest whole (fun _ e => h.subtree (T.member e)) a b
  intro B v rule bv
  rcases rule with direct | old
  · exact ⟨B,direct,bv,fun _ t => t⟩
  obtain ⟨p,m,dv,sub⟩ := covered_rules h g (.inl old) bv
  exact ⟨_,(rules _).mpr ⟨p,m,rfl⟩,dv,sub⟩

end Orienteering.Growth.Param
