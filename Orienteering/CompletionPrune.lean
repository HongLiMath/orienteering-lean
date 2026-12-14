import Orienteering.CompletionTree
import Orienteering.HybridPrune

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

def rules (H : Pairs V) (fs : List (Frame V)) :=
  (candidates fs).filter fun p => !(H.any fun e => p e.1 || p e.2)

def keep (I : Instance V) (H : Pairs V) (fs : List (Frame V)) :=
  sweep (finish I H fs).links (rules H fs) I.vertices I.vertices.length

def guarded (T : Hierarchy V) (H : Pairs V) :=
  Prune.select T (fun D => ¬ hits (onPath H) D)

omit [DecidableEq V] in
theorem avoids (H : Pairs V) (p : V → Bool) :
    (!(H.any fun e => p e.1 || p e.2)) = true ↔ ¬ hits (onPath H) (accepts p) := by
  rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.any_eq_true]
  simp only [Bool.or_eq_true]
  constructor
  · rintro no ⟨x,⟨e,m,rfl | rfl⟩,hx⟩
    · exact no ⟨e,m,.inl hx⟩
    exact no ⟨e,m,.inr hx⟩
  rintro no ⟨e,m,a | b⟩
  · exact no ⟨_,⟨e,m,.inl rfl⟩,a⟩
  exact no ⟨_,⟨e,m,.inr rfl⟩,b⟩

theorem describes (h : History I A lam fs s) (H : Pairs V) :
    Wood.Describes (guarded h.hierarchy H) (rules H fs) := by
  intro D
  change Rule fs D ∧ ¬ hits (onPath H) D ↔ _
  rw [rules_iff]
  constructor
  · rintro ⟨⟨p,m,rfl⟩,no⟩
    exact ⟨p,List.mem_filter.mpr ⟨m,(avoids _ _).mpr no⟩,rfl⟩
  rintro ⟨p,m,rfl⟩
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  exact ⟨⟨p,a,rfl⟩,(avoids _ _).mp b⟩

structure Pruned (h : History I A lam fs s) (H : Pairs V) (xs : List V) : Prop where
  cuts : Blocks (guarded h.hierarchy H) (finish I H fs).graph full (members xs)
  stable : Stable (guarded h.hierarchy H) (finish I H fs).graph (members xs)

theorem pruned (h : History I A lam fs s) (H : Pairs V) : Pruned h H (keep I H fs) := by
  obtain ⟨cut,stable⟩ := Wood.pruneTree_spec I (finish I H fs) (describes h H)
  exact ⟨cut,stable⟩

variable {h : History I A lam fs s}

theorem Pruned.all (p : Pruned h H xs) :
    Blocks h.hierarchy (finish I H fs).graph full (members xs) := by
  have tr := p.cuts
  generalize full = U at tr ⊢
  generalize members xs = M at tr ⊢
  induction tr with
  | stop => exact .stop _
  | cut rule leaf _ ih => exact .cut rule.1 leaf ih

theorem Pruned.fixed (p : Pruned h H xs) (m : A x = true) : x ∈ xs :=
  p.all.root (h.safe m) trivial

theorem Pruned.used (p : Pruned h H xs) (m : onPath H x) : x ∈ xs :=
  p.cuts.root (fun _ r d => r.2 ⟨_,m,d⟩) trivial

theorem Pruned.connected (p : Pruned h H xs) (span : ∀ v, s.rep v = s.rep x) :
    Connected (finish I H fs).graph (members xs) full :=
  p.cuts.connected (tree h H span).spanning

/-- Only surviving edges outside the initial forest will be doubled. -/
def real (I : Instance V) (H : Pairs V) (fs : List (Frame V)) (xs : List V) :=
  (finish I H fs).links.filter fun e =>
    decide (e.1 ∈ xs ∧ e.2 ∈ xs ∧ (seed I H).name e.1 ≠ (seed I H).name e.2)

theorem real_iff :
    (x,y) ∈ real I H fs xs ↔ (x,y) ∈ (finish I H fs).links ∧ x ∈ xs ∧ y ∈ xs ∧
      (seed I H).name x ≠ (seed I H).name y := by
  simp [real]

theorem real_edges (e : (V × V)) (m : e ∈ real I H fs xs) :
    members xs e.1 ∧ members xs e.2 ∧ (graph fs).edge e.1 e.2 := by
  obtain ⟨u,v⟩ := e
  obtain ⟨link,a,b,ne⟩ := real_iff.mp m
  refine ⟨a,b,?_⟩
  have edge : (finish I H fs).graph.edge u v := .inl link
  rcases Wood.origins edge with virt | orig
  · exact (ne ((seed_valid I H).internal virt)).elim
  exact orig

theorem real_bound (I : Instance V) (H : Pairs V) (fs : List (Frame V)) (xs : List V) :
    (real I H fs xs).length ≤ H.length + fs.length := by
  have a := Wood.scan_length I (Wood.empty V) H
  change (seed I H).links.length ≤ 0 + H.length at a
  have b := Wood.scan_length I (seed I H) (links fs)
  have c : (links fs).length ≤ fs.length := List.length_filterMap_le _ _
  apply Nat.le_trans (List.length_filter_le _ _)
  apply Nat.le_trans b
  omega

end Orienteering.Growth.Completion
