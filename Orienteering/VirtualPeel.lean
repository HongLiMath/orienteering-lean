import Orienteering.VirtualTransfer
import Orienteering.MarkedMenu

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

namespace Virtual
variable {b : Wood V} {H' ds qs : Pairs V} {e : V × V} {u : V}


/-- From a pruned set with one distinguished vertex, all possible
first pruning rules form a chain. We may restore all of them at once. -/
theorem peel (I : Instance V) (h : Wood.Lists T bs ps)
    (safe : Safe T x) (root : members xs x)
    (tree : Forest f.graph (members xs)) (conn : Connected f.graph (members xs) full)
    (blocks : Compatible T f.graph (members xs)) (tag : Marked T f.graph (members xs) u) :
    let M := members xs
    let K := members (f.survivors ps xs)
    Wood.Order (Charged T f.graph f.graph M) M K (Wood.plan I f bs ps xs) := by
  have live : Live T f.graph (members xs) := ⟨tree,conn,fun a b c => blocks a b c,tag.chain⟩
  obtain ⟨trace,_⟩ := Wood.plan_ok I f xs h
  apply (trace.order live root safe).inherit (G := f.graph) (M := members xs)
    ⟨fun _ m => m,fun _ m => m⟩
  rintro R i kept ⟨S,d⟩
  refine ⟨⟨S,d,kept.1,?_⟩,d.leaf⟩
  intro ac idle es part ok
  exact tree_degree (tree.restrict kept.1) d part (fun _ m => kept.2 _ (ok _ m))

theorem peel_from (I : Instance V) (h : Wood.Lists T bs ps)
    (safe : Safe T x) (tree : f.Tree)
    (blocks : Compatible T f.graph full)
    (tr : Blocks T f.graph full (members xs)) (tag : Marked T f.graph (members xs) u) :
    let M := members xs
    let K := members (f.survivors ps I.vertices)
    Wood.Order (Charged T f.graph f.graph M) M K (Wood.plan I f bs ps xs) := by
  have run := peel I h safe (tr.root safe trivial) (tree.acyclic.restrict tr.sub)
    (tr.connected tree.spanning) (fun _ _ a b c => tr.connected (blocks a b c)) tag
  obtain ⟨a,b⟩ := Wood.survivors_ok f I.vertices h.2
  rw [members_all] at a
  obtain ⟨c,d⟩ := Wood.survivors_ok f xs h.2
  have eq := a.unique (Wood.follow tr c) tree.spanning trivial safe b d
  rw [eq]
  exact run

def middle (f : Wood V) (ps : List (V → Bool)) (xs : List V) (v : V) :=
  f.survivors (Wood.protecting ps v) xs

omit [DecidableEq V] in
theorem retain (h : Blocks T E U F) (mem : F v) : Blocks (protect T v) E U F := by
  induction h with
  | stop => exact .stop _
  | cut r l tr ih => exact .cut ⟨r,(tr.sub mem).2⟩ l (ih mem)

theorem two_steps (I : Instance V) (h : Wood.Lists T bs ps)
    (safe : Safe T x) (tree : f.Tree) (blocks : Compatible T f.graph full)
    (loss : Lost T E f.graph u v) (tr : Blocks T E full (members xs)) (stable : Stable T E (members xs)) :
    ∃ z, (z = v ∨ z = x) ∧
    let mid := middle f ps xs z
    let K := members (f.survivors ps I.vertices)
    Blocks (protect T z) f.graph full (members xs) ∧
      Wood.Order (Charged (protect T z) f.graph f.graph (members xs)) (members xs) (members mid)
        (Wood.plan I f bs (Wood.protecting ps z) xs) ∧
      Blocks T f.graph full (members mid) ∧
      Wood.Order (Charged T f.graph f.graph (members mid)) (members mid) K (Wood.plan I f bs ps mid) := by
  have a := transfer loss tr trivial safe tree.spanning
  obtain ⟨z,same,mem,chosen⟩ : ∃ z, (z = v ∨ z = x) ∧ members xs z ∧ (members xs v → z = v) := by
    by_cases inV : members xs v
    · exact ⟨v,.inl rfl,inV,fun _ => rfl⟩
    exact ⟨x,.inr rfl,a.root safe trivial,fun m => (inV m).elim⟩
  have one := peel I (h.protectedBy z) (x := x) (fun _ d => safe d.1) (a.root safe trivial)
    (tree.acyclic.restrict a.sub) (a.connected tree.spanning)
    (fun _ _ d b s => a.connected (blocks d.1 b s)) (mark loss stable chosen)
  obtain ⟨p,done⟩ := Wood.survivors_ok f xs (h.protectedBy z).2
  have next := Wood.follow a (p.extend (.stop _))
  have marker : Marked T f.graph (members (middle f ps xs z)) z :=
    fun _ d l => Classical.byContradiction fun no => done ⟨d,no⟩ l
  exact ⟨z,same,retain a mem,one,next,peel_from I h safe tree blocks next marker⟩


end Virtual

end Orienteering.Growth.Completion
