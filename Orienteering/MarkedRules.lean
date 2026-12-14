import Orienteering.MarkedIntegral

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

/-- The completed tree can disconnect original blocks meeting H.
Rule deletion needs connectivity only *inside* a removable block. -/
theorem untouched (h : History I A lam fs s) (d : Block fs s D)
    (no : ¬ hits (onPath H) D) : Connected (finish I H fs).graph full D := by
  rcases d with ⟨a,m,v,rfl⟩ | ⟨v,rfl⟩
  · obtain ⟨pre,post,eq,hp⟩ := prefix_history h m
    have c := persists I H pre post v
    rw [inside hp no,← eq] at c
    exact c
  have c := (valid I H fs).connected v
  rw [inside h no] at c
  exact c

theorem compatible (h : History I A lam fs s) (H : Pairs V) :
    Compatible (guarded h.hierarchy H) (finish I H fs).graph full := by
  intro C D pr d sub
  exact untouched h d (fun ⟨u,m,k⟩ => pr.2 ⟨u,m,sub k⟩)

omit [DecidableEq V] in
theorem preserve (ord : Wood.Order (Charged T E G M) U Z vs)
    (mem : (F,v) ∈ Wood.states U vs) : Inherited G U F := by
  induction ord with
  | stop => contradiction
  | @del U Z w ws live step tail ih =>
    rw [Wood.states,List.mem_cons] at mem
    rcases mem with eq | m
    · cases eq; exact ⟨fun _ a => a,fun _ b => b⟩
    obtain ⟨S,d⟩ := step
    have first := (show Inherited G U U from ⟨fun _ a => a,fun _ b => b⟩).remove d.leaf
    have rest := ih m
    exact ⟨rest.1.trans first.1,fun B c => rest.2 B (first.2 B c)⟩

theorem rule_step (h : History I A lam fs s) (H : Pairs V)
    (fixed : A x = true) (span : ∀ u, s.rep u = s.rep x) (p : V → Bool) :
    let f := finish I H fs
    let ps := rules H fs
    let big := members (f.survivors (Wood.exceptFor I ps p) I.vertices)
    let small := members (keep I H fs)
    let order := Wood.restore I f (blockList I fs s) ps I.vertices p
    let T := guarded h.hierarchy H
    Blocks T f.graph full big ∧ Wood.Order (Charged T f.graph f.graph big) big small order := by
  let f := finish I H fs
  let ps := rules H fs
  have lists : Wood.Lists (guarded h.hierarchy H) (blockList I fs s) ps :=
    ⟨(blockList_ok h).1,describes h H⟩
  have cut := (Wood.survivors_ok f I.vertices (lists.exceptFor I p).2).1
  rw [members_all] at cut
  have safe : Safe (guarded h.hierarchy H) x := fun _ z => h.safe fixed z.1
  refine ⟨cut.extend (.stop _),Wood.rule_order (f := f) I lists p safe (I.complete x) ?_ ?_ ?_⟩
  · rw [members_all]; exact (valid I H fs).forest
  · rw [members_all]; exact (tree h H span).spanning
  rw [members_all]; exact compatible h H

theorem during (h : History I A lam fs s) (H : Pairs V)
    (span : ∀ u, s.rep u = s.rep x)
    (cut : Blocks (guarded h.hierarchy H) (finish I H fs).graph full M)
    (ord : Wood.Order (Charged (guarded h.hierarchy H) (finish I H fs).graph
      (finish I H fs).graph M) M (members (keep I H fs)) vs)
    (mem : (members xs,v) ∈ Wood.states M vs) :
    During I A H fs xs v ∧ Charged (guarded h.hierarchy H)
      (finish I H fs).graph (finish I H fs).graph M (members xs) v := by
  have whole := cut.connected (tree h H span).spanning
  obtain ⟨_,sub,pt⟩ := ord.stage (f := finish I H fs) whole mem
  obtain ⟨S,mark⟩ := pt
  have small := pruned h H
  exact ⟨⟨fun _ a => sub (small.fixed a),fun _ b => sub (small.used b),
    fun D c => (preserve ord mem).2 D (cut.connected c),
    fun _ d no => mark.allMarks ⟨d,no⟩⟩,S,mark⟩

end Orienteering.Growth.Completion
