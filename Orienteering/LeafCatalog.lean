import Orienteering.LeafIntegral

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {fs gs : List (Frame V)} {i j : V}


def blockList (I : Instance V) (fs : List (Frame V)) (s : State V) :=
  ((fs.map Frame.before ++ [s]).flatMap fun a =>
    I.vertices.map fun v w => decide (a.rep w = a.rep v))

theorem blockList_ok (h : History I A lam fs s) :
    Wood.Lists h.hierarchy (blockList I fs s) (candidates fs) := by
  refine ⟨?_,fun _ => rules_iff⟩
  intro D
  change Block fs s D ↔ _
  simp only [blockList,List.mem_flatMap,List.mem_append,List.mem_map,List.mem_singleton]
  have cell (a : State V) (v : V) :
      accepts (fun w => decide (a.rep w = a.rep v)) = a.cell v := by
    funext w; simp [State.cell,accepts]
  constructor
  · rintro (⟨f,m,v,rfl⟩ | ⟨v,rfl⟩)
    · exact ⟨_,⟨f.before,.inl ⟨f,m,rfl⟩,v,I.complete v,rfl⟩,(cell ..).symm⟩
    exact ⟨_,⟨s,.inr rfl,v,I.complete v,rfl⟩,(cell ..).symm⟩
  rintro ⟨b,⟨a,old,v,_,rfl⟩,rfl⟩
  rw [cell]
  rcases old with ⟨f,m,rfl⟩ | rfl
  · exact .inl ⟨f,m,v,rfl⟩
  exact current _ _ _

theorem blockList_size (I : Instance V) (fs : List (Frame V)) (s : State V) :
    (blockList I fs s).length = (fs.length + 1) * I.vertices.length := by
  induction fs with
  | nil => simp [blockList]
  | cons f fs ih =>
    simp only [blockList,List.map_cons,List.cons_append,List.flatMap_cons,List.length_append,
      List.length_map,List.length_cons] at ih ⊢
    simp only [ih,Nat.add_mul,Nat.one_mul]
    omega

omit [DecidableEq V] in
theorem members_all (I : Instance V) : members I.vertices = full := by
  funext v; exact propext (iff_of_true (I.complete v) trivial)

/-- Withhold one rule from the actual growth record, leaving duplicate
masks harmless. Both vertex sets are computed by sweep. -/
def without (I : Instance V) (fs : List (Frame V)) (p : V → Bool) :=
  sweep (links fs) (Wood.exceptFor I (candidates fs) p) I.vertices I.vertices.length

def restoreList (I : Instance V) (fs : List (Frame V)) (s : State V) (p : V → Bool) :=
  Wood.restore I ⟨s.rep,links fs⟩ (blockList I fs s) (candidates fs) I.vertices p

theorem restore_ok (h : History I A lam fs s) (fixed : A x = true)
    (whole : Connected (graph fs) full full) (p : V → Bool) :
    let M := members (without I fs p)
    Blocks h.hierarchy (graph fs) full M ∧
      Wood.Order (Charged h.hierarchy (graph fs) (graph fs) M)
        M (members (kept I fs)) (restoreList I fs s p) := by
  let f : Wood V := ⟨s.rep,links fs⟩
  have ok := blockList_ok h
  have a := (Wood.survivors_ok f I.vertices (ok.exceptFor I p).2).1
  rw [members_all] at a
  have more : Blocks h.hierarchy (graph fs) full (members (without I fs p)) := by
    exact a.extend (.stop _)
  refine ⟨more,Wood.rule_order (f := f) I ok p (h.safe fixed) (I.complete x) ?_ ?_ ?_⟩
  · rw [members_all]; exact h.forest
  · rw [members_all]; exact whole
  · rw [members_all]
    exact fun _ _ _ b _ => h.subtree b

end Orienteering.Growth.Param
