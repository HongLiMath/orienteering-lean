import Orienteering.ReturnExpand

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Restricted
variable {B X C Y : Region V} {J : Region V → Prop} {d : Frame V} {ε : Rat} {u : V}

namespace Return
open Virtual Addition
variable {l r limit η τ : Rat} {K : Region V} {qs : List (V → Bool)}
  {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V}


def protectList (H : Pairs V) (ps : List (V → Bool)) :=
  ps.filter fun p => !(H.any fun e => p e.1 || p e.2)

omit [DecidableEq V] in
theorem protect_spec (rules : Wood.Describes T ps) (H : Pairs V) :
    Wood.Describes (guarded T H) (protectList H ps) := by
  intro D
  change T.rule D ∧ ¬ hits (onPath H) D ↔ _
  rw [rules]
  constructor
  · rintro ⟨⟨p,m,rfl⟩,out⟩
    exact ⟨p,List.mem_filter.mpr ⟨m,(avoids _ _).mpr out⟩,rfl⟩
  rintro ⟨p,m,rfl⟩
  obtain ⟨mem,o⟩ := List.mem_filter.mp m
  exact ⟨⟨p,mem,rfl⟩,(avoids _ _).mp o⟩

theorem matching (h : History I A l fs s) (g : History I A r gs q)
    (fixed : A x = true) (span : ∀ v, s.rep v = s.rep x)
    (d : Block fs s (members xs)) (root : x ∈ xs) (inH : Prune.Sub (onPath H) (members xs))
    (rules : Wood.Describes (commonHierarchy h gs q) ps) :
    let f := finish I H fs
    Wood.localScore I f (protectList H ps) xs ≤ value I (clip I H fs xs) ∧
    Wood.localScore I f (protectList H ps) xs = score I H fs xs ps := by
  let f := finish I H fs
  let T := commonHierarchy h gs q
  let R := withOld T (Rule fs) (fun _ p => h.hierarchy.member p)
  have union : Wood.Describes R (candidates fs ++ ps) := by
    intro D
    change T.rule D ∨ Rule fs D ↔ _
    rw [rules,rules_iff]
    simp only [List.mem_append]
    grind
  obtain ⟨a,b⟩ := Wood.survivors_ok f xs (protect_spec rules H)
  obtain ⟨c,e⟩ := Wood.survivors_ok f xs (protect_spec union H)
  have tree := Completion.tree h H span
  have whole : Connected f.graph (members xs) full := Wood.induced_conn (contains h d inH)
  have safe : Safe (guarded R H) x :=
    fun _ p => p.1.elim (fun t => piece_safe h g fixed t) (fun t => h.safe fixed t)
  have old : Stable (guarded h.hierarchy H) f.graph
      (members (Wood.survivors f (protectList H ps) xs)) := by
    apply extra_stable (T := guarded T H) I (tree.acyclic.restrict (fun _ _ => trivial)) whole
      (fun _ e => intersection I tree (contains h d inH) (untouched h (T.member e.1) e.2)) a b
    intro B v rule bv
    obtain ⟨D,t,dv,sub⟩ := cover_piece I (H := joint fs s gs q)
      (fun v => ⟨singleton_block h v,singleton_block g v⟩) rule.1 bv
    exact ⟨D,⟨.inl t,fun ⟨u,m,w⟩ => rule.2 ⟨u,m,sub w⟩⟩,dv,sub⟩
  have inc := (clip_spec h H xs).1.preserve a.sub
    (a.root (r := x) (fun _ t => piece_safe h g fixed t.1) root)
    (fun _ t => h.safe fixed t.1) (a.connected whole) old (fun _ _ _ _ edge => edge)
  have stable : Stable (guarded R H) f.graph (members (Wood.survivors f (protectList H ps) xs)) := by
    rintro D ⟨p | p,out⟩
    · exact b ⟨p,out⟩
    exact old ⟨p,out⟩
  have eq := (more_rules (R := guarded R H) a (fun _ m => ⟨.inl m.1,m.2⟩)).unique
    c whole root safe stable e
  constructor
  · rw [Wood.localScore_eq,Strip.same_value]
    exact rewardSet_mono I inc
  rw [score,Wood.localScore_eq,Wood.localScore_eq]
  exact congrArg (rewardSet I) eq


end Return

end Restricted

end Orienteering.Growth.Completion
