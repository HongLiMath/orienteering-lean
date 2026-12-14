import Orienteering.RestrictedBridge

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

open Virtual
variable {H' : Pairs V} {vs' ls ms : List V} {δ : Rat}

theorem peel_to (I : Instance V) (h : Wood.Lists T bs ps)
    (safe : Safe T x) (root : x ∈ ys) (tree : f.Tree)
    (connected : Connected f.graph (members ys) full)
    (blocks : Compatible T f.graph (members ys))
    (tr : Blocks T f.graph (members ys) (members xs)) (tag : Marked T f.graph (members xs) u) :
    let M := members xs
    let K := members (f.survivors ps ys)
    Wood.Order (Charged T f.graph f.graph M) M K (Wood.plan I f bs ps xs) := by
  have run := peel I h safe (tr.root safe root) ((tree.acyclic.restrict (F := members ys) (fun _ _ => trivial)).restrict tr.sub)
    (tr.connected connected) (fun _ _ a b c => tr.connected (blocks a b c)) tag
  obtain ⟨a,b⟩ := Wood.survivors_ok f ys h.2
  obtain ⟨c,d⟩ := Wood.survivors_ok f xs h.2
  have eq := a.unique (Wood.follow tr c) connected root safe b d
  rw [eq]
  exact run

theorem two_orders (I : Instance V) (h : Wood.Lists T bs ps)
    (safe : Safe T x) (root : x ∈ ys) (tree : f.Tree)
    (connected : Connected f.graph (members ys) full) (blocks : Compatible T f.graph (members ys))
    (loss : Lost T E f.graph u v) (tr : Blocks T E (members ys) (members xs)) (stable : Stable T E (members xs)) :
    ∃ z, (z = v ∨ z = x) ∧
    let mid := middle f ps xs z
    let K := members (f.survivors ps ys)
    Blocks (protect T z) f.graph (members ys) (members xs) ∧
      Wood.Order (Charged (protect T z) f.graph f.graph (members xs)) (members xs) (members mid)
        (Wood.plan I f bs (Wood.protecting ps z) xs) ∧
      Blocks T f.graph (members ys) (members mid) ∧
      Wood.Order (Charged T f.graph f.graph (members mid)) (members mid) K (Wood.plan I f bs ps mid) := by
  have a := transfer loss tr root safe connected
  obtain ⟨z,same,mem,chosen⟩ : ∃ z, (z = v ∨ z = x) ∧ members xs z ∧ (members xs v → z = v) := by
    by_cases inV : members xs v
    · exact ⟨v,.inl rfl,inV,fun _ => rfl⟩
    exact ⟨x,.inr rfl,a.root safe root,fun m => (inV m).elim⟩
  have one := peel I (h.protectedBy z) (x := x) (fun _ d => safe d.1) (a.root safe root)
    ((tree.acyclic.restrict (F := members ys) (fun _ _ => trivial)).restrict a.sub) (a.connected connected)
    (fun _ _ d b s => a.connected (blocks d.1 b s)) (mark loss stable chosen)
  obtain ⟨p,done⟩ := Wood.survivors_ok f xs (h.protectedBy z).2
  have next := Wood.follow a (p.extend (.stop _))
  have marker : Marked T f.graph (members (middle f ps xs z)) z :=
    fun _ d l => Classical.byContradiction fun no => done ⟨d,no⟩ l
  exact ⟨z,same,retain a mem,one,next,peel_to I h safe root tree connected blocks next marker⟩



theorem pending_at (h : History I A lam fs s) (span : ∀ j, s.rep j = s.rep x)
    (dom : Domain A q H X B) (bl : Block fs s B)
    (rulesIn : ∀ D, (guarded h.hierarchy H).rule D → ¬ D u → T.rule D)
    (tr : Blocks T (finish I H fs).graph B M)
    (ord : Wood.Order (Charged T (finish I H fs).graph (finish I H fs).graph M) M Z vs)
    (done : Blocks (guarded h.hierarchy H) (finish I H fs).graph B Z)
    (mem : (members xs,v) ∈ Wood.states M vs) : Pending I A H fs xs v u := by
  obtain ⟨_,sub,S,pt⟩ := ord.stage (f := finish I H fs)
    (tr.connected (conn h dom bl)) mem
  refine ⟨fun _ a => sub (done.root (fun _ r => h.safe a r.1) (dom.fixed a)),
    fun _ a => sub (done.root (fun _ r d => r.2 ⟨_,a,d⟩) (dom.used a)),
    fun _ c => (preserve ord mem).2 _ (tr.connected
      (intersection I (tree h H span) (contains h bl dom.used) c)),?_⟩
  intro D rule no leaf
  by_cases inside : D u
  · exact .inr inside
  exact .inl (pt.allMarks (rulesIn D ⟨rule,no⟩ inside) leaf)


end Restricted

end Orienteering.Growth.Completion
