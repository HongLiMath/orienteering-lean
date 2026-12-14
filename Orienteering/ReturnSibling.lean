import Orienteering.ReturnAll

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


theorem clip_le (h : History I A lam fs s) (fixed : A x = true) (root : x ∈ xs)
    (d : Block fs s (members xs)) (inH : Prune.Sub (onPath H) (members xs))
    (sub : Prune.Sub (members xs) (members ys)) :
    value I (clip I H fs xs) ≤ value I (clip I H fs ys) := by
  obtain ⟨a,b⟩ := clip_spec h H xs
  have c := (clip_spec h H ys).1
  have safe : Safe (guarded h.hierarchy H) x := fun _ e => h.safe fixed e.1
  have le := c.preserve (fun _ t => sub (a.sub t)) (a.root safe root) safe
    (a.connected (Wood.induced_conn (contains h d inH))) b (fun _ _ _ _ e => e)
  rw [Strip.same_value,Strip.same_value]
  exact rewardSet_mono I le

theorem clip_eq (h : History I A lam fs s) (fixed : A x = true) (root : x ∈ xs)
    (d : Block fs s (members xs)) (inH : Prune.Sub (onPath H) (members xs))
    (same : members xs = members ys) :
    value I (clip I H fs xs) = value I (clip I H fs ys) := by
  obtain ⟨a,b⟩ := clip_spec h H xs
  obtain ⟨c,e⟩ := clip_spec h H ys
  rw [← same] at c
  have safe : Safe (guarded h.hierarchy H) x := fun _ e => h.safe fixed e.1
  have eq := a.unique c (Wood.induced_conn (contains h d inH)) root safe b e
  rw [Strip.same_value,Strip.same_value]
  exact congrArg (rewardSet I) eq

theorem branch_leaf (h : History I A lam fs s) (root : D x) (inH : Prune.Sub (onPath H) D)
    (t : Sibling (Block fs s) C D K) :
    Leaf (finish I H fs).graph C K := by
  obtain ⟨v,kv⟩ := block_point t.extra
  have out : ¬ hits (onPath H) K := fun ⟨_,m,d⟩ => t.dis (inH m) d
  have aux : Sibling (Connected (finish I H fs).graph full) C D K :=
    ⟨contains h t.parent (inH.trans t.left),contains h t.old inH,untouched h t.extra out,t.dis,t.cover⟩
  exact aux.leaf (valid I H fs).forest (fun _ k => k) root kv

theorem sibling_le (a : Allowed I A lam μ err fs s us X [p]) (fixed : A x = true)
    (root : x ∈ xs) (inH : Prune.Sub (onPath H) (members xs))
    (t : Sibling (Block fs s) (members ys) (members xs) (accepts p)) :
    score I H fs ys [p] ≤ value I (clip I H fs xs) := by
  let f := finish I H fs
  have leaf := branch_leaf a.hist (x := x) root inH t
  have cut : Blocks (a.hierarchy H) f.graph (members ys) (members xs) := by
    have out : ¬ hits (onPath H) (accepts p) := fun ⟨_,m,d⟩ => t.dis (inH m) d
    have b : Blocks (a.hierarchy H) f.graph (members ys) (rest (members ys) (accepts p)) :=
      .cut ⟨.inr ⟨p,.head _,rfl⟩,out⟩ leaf (.stop _)
    rw [t.remove] at b
    exact b
  obtain ⟨run,stable⟩ := Wood.survivors_ok f ys (a.lists H).2
  have c := run.connected (Wood.induced_conn (contains a.hist t.parent (inH.trans t.left)))
  have safe := a.fixed H fixed
  have kept := run.root safe (t.left root)
  have inside := cut.preserve run.sub kept safe c stable (fun _ _ _ _ e => e)
  have old := (clip_spec a.hist H xs).1
  have more := more_rules (R := a.hierarchy H) old (fun _ d => ⟨.inl d.1,d.2⟩)
  have le := more.preserve inside kept safe c stable (fun _ _ _ _ e => e)
  rw [score,Wood.localScore_eq,Strip.same_value]
  exact rewardSet_mono I le


end Return

end Restricted

end Orienteering.Growth.Completion
