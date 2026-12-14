import Orienteering.LeafLists

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

/-- Start from the solution with the rule for p disabled. The vertex
order for restoring it is fixed without reference to the reward quota. -/
def restore (I : Instance V) (f : Wood V) (bs ps : List (V → Bool))
    (xs : List V) (p : V → Bool) :=
  plan I f bs ps (survivors f (exceptFor I ps p) xs)

theorem rule_order (I : Instance V) (h : Lists T bs ps)
    (p : V → Bool) (safe : Safe T v) (root : v ∈ xs)
    (tree : Forest f.graph (members xs)) (conn : Connected f.graph (members xs) full)
    (blocks : Compatible T f.graph (members xs)) :
    let L := members (survivors f (exceptFor I ps p) xs)
    let K := members (survivors f ps xs)
    Order (Charged T f.graph f.graph L) L K (restore I f bs ps xs p) := by
  let ys := survivors f (exceptFor I ps p) xs
  let L := members ys
  obtain ⟨large,ls⟩ := survivors_ok f xs (h.exceptFor I p).2
  obtain ⟨small,ks⟩ := survivors_ok f xs h.2
  have chain : SingleChain T f.graph L full := by
    intro A B a b _ _ la lb sep
    have eqA : A = accepts p := Classical.byContradiction fun t => ls ⟨a,t⟩ la
    have eqB : B = accepts p := Classical.byContradiction fun t => ls ⟨b,t⟩ lb
    obtain ⟨w,_,e⟩ := la
    exact sep e.1.2.2.1 ((eqA.trans eqB.symm) ▸ e.1.2.2.1)
  have live : Live T f.graph L :=
    ⟨tree.restrict large.sub,large.connected conn,
      fun d b s => large.connected (blocks d b s),chain⟩
  obtain ⟨trace,stable⟩ := plan_ok I f ys h
  have eq := small.unique (large.extend trace.blocks) conn root safe ks stable
  have ord := trace.order live (large.root (r := v) (fun _ a => safe a.1) root) safe
  rw [← eq] at ord
  apply ord.inherit (G := f.graph) (M := L) ⟨fun _ t => t,fun _ t => t⟩
  rintro R i kept ⟨S,d⟩
  refine ⟨⟨S,d,kept.1,?_⟩,d.leaf⟩
  intro ac idle es part ok
  exact tree_degree (tree.restrict (kept.1.trans large.sub)) d part
    (fun _ m => kept.2 _ (ok _ m))

theorem rule_trace (I : Instance V) (h : Lists T bs ps)
    (p : V → Bool) (safe : Safe T v) (root : v ∈ xs)
    (tree : Forest f.graph (members xs)) (conn : Connected f.graph (members xs) full)
    (blocks : Compatible T f.graph (members xs)) :
    let L := members (survivors f (exceptFor I ps p) xs)
    let K := members (survivors f ps xs)
    let vs := restore I f bs ps xs p
    Trace (Charged T f.graph f.graph L) L K (states L vs) ∧ vs.length ≤ I.vertices.length := by
  have r := rule_order I h p safe root tree conn blocks
  exact ⟨r.trace,r.length I⟩

end Wood

end Orienteering.Growth.Param
