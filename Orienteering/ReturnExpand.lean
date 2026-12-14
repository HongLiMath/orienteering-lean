import Orienteering.ReturnSibling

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

variable (a₀ : Allowed I A lam μ err fs s us (vertices b.x b.y zs) [])
  (c₀ : Context I A b fs s q J B t ε anchors zs β W L R)


def expansions (I : Instance V) (b : Plan V) (fs : List (Frame V)) (s : State V) :=
  let bs := blockList I fs s
  bs.flatMap fun c => bs.flatMap fun p => release I b fs s (inBlock I c) [p]

include a₀ c₀ in
theorem Allowed.branch (k : Inside b fs s zs B (members ys))
    (holds : Prune.Sub (vertices b.x b.y zs) (members xs))
    (used : Prune.Sub (onPath b.H) (members xs))
    (sib : Sibling (Block fs s) (members ys) (members xs) (accepts p))
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : release I b fs s ys [p] ⊆ slot.menu) :
    Bridge slot (4*μ) (bill b I fs us zs anchors W L R err ε t)
      (value I (clip I b.H fs xs)) (value I (clip I b.H fs ys)) := by
  have a := a₀.sibling c₀.incl c₀.suit.fixed holds sib
  exact .decrease (sibling_le a c₀.suit.fixed (holds (.head _)) used sib)
    (a.release_all c₀ k target base items)

/- An arbitrary starting block can be used. This matters when the
right sample contains a larger block than the left one. -/
include a₀ c₀ in
theorem Allowed.expand (start : Block fs s (members xs))
    (holds : Prune.Sub (vertices b.x b.y zs) (members xs))
    (used : Prune.Sub (onPath b.H) (members xs))
    (last : Inside b fs s zs B (members ys))
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : expansions I b fs s ⊆ slot.menu) :
    Bridge slot (4*μ) (bill b I fs us zs anchors W L R err ε t)
      (value I (clip I b.H fs xs)) (value I (clip I b.H fs ys)) := by
  let H' := Block fs s
  let P := fun C => ∀ ys, members ys = C → H' C → Prune.Sub (members xs) C → Prune.Sub C B →
    Bridge slot (4*μ) (bill b I fs us zs anchors W L R err ε t)
      (value I (clip I b.H fs xs)) (value I (clip I b.H fs ys))
  have mx : members xs b.x := holds (.head _)
  have fixed := c₀.suit.fixed
  have done (C) (sub : Prune.Sub C (members xs)) : P C := by
    intro ws same d keep _
    have sub' : Prune.Sub (members ws) (members xs) := same.symm ▸ sub
    have kp : Prune.Sub (members xs) (members ws) := same.symm ▸ keep
    exact .decrease (clip_le a₀.hist fixed (kp mx) (same.symm ▸ d) (used.trans kp) sub') (.stop _)
  have step (C D K) (sib : Sibling H' C D K) (h : Prune.Sub (members xs) D) (prev : P D) : P C := by
    intro ws same c keep sub
    obtain ⟨p,pm,rfl⟩ := ((blockList_ok a₀.hist).1 K).mp sib.extra
    obtain ⟨r,rm,eq⟩ := listed_block a₀.hist c
    obtain ⟨l,_,beq⟩ := listed_block a₀.hist sib.old
    have carrier : Inside b fs s zs B (members (inBlock I r)) := by
      rw [eq]
      exact ⟨c,holds.trans keep,used.trans keep,sub⟩
    rw [clip_eq a₀.hist fixed (show members ws b.x from same.symm ▸ keep mx)
      (same.symm ▸ c) (by rw [same]; exact used.trans keep) (same.trans eq.symm)]
    refine (prev _ beq sib.old h (sib.left.trans sub)).append ?_
    refine a₀.branch c₀ (p := p) carrier (by rw [beq]; exact holds.trans h)
      (by rw [beq]; exact used.trans h) (by rw [beq,eq]; exact sib) target base ?_
    intro e me
    exact items (List.mem_flatMap.mpr ⟨r,rm,List.mem_flatMap.mpr ⟨p,pm,me⟩⟩)
  have go (D) (binary : Binary H' D) : P D := by
    induction binary with
    | tip single =>
      intro ws same c sub w
      exact done _ (fun v t => by rw [← single b.x v (sub mx) t]; exact mx) ws same c sub w
    | @fork C D K hd hk dis union _ _ ih jh =>
      intro ws same c sub w
      by_cases left : Prune.Sub (members xs) D
      · exact step C D K ⟨c,hd,hk,dis,union⟩ left ih ws same c sub w
      by_cases right : Prune.Sub (members xs) K
      · exact step C K D ⟨c,hk,hd,fun _ k d => dis d k,fun v => (union v).trans or_comm⟩
          right jh ws same c sub w
      have inside (J K) (j : H' J) (no : ¬ Prune.Sub (members xs) J)
          (other : ¬ Prune.Sub (members xs) K) (e : ∀ v, C v ↔ J v ∨ K v) :
          Prune.Sub J (members xs) := by
        rcases a₀.hist.nested start j with bad | ok | away
        · exact (no bad).elim
        · exact ok
        exact (other fun v m => ((e v).mp (sub m)).resolve_left (away m)).elim
      have first := inside D K hd left right union
      have second := inside K D hk right left (fun v => (union v).trans or_comm)
      exact done _ (fun v cv => ((union v).mp cv).elim (fun d => first d) (fun k => second k))
        ws same c sub w
  rcases a₀.hist.nested start last.block with up | down | away
  · exact go _ (a₀.hist.binary last.block) ys rfl last.block up last.sub
  · exact .decrease (clip_le a₀.hist fixed last.root last.block last.used down) (.stop _)
  exact (away mx last.root).elim


end Return

end Restricted

end Orienteering.Growth.Completion
