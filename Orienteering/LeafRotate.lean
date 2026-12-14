import Orienteering.LeafRule

namespace Orienteering.Growth.Param

open Prune

namespace Wood

variable {V : Type} [DecidableEq V] {I : Instance V} {T : Hierarchy V}
  {f : Wood V} {xs ys vs : List V} {bs ps : List (V → Bool)} {p r : V → Bool}
  {U S F Z : Region V} {E : Prune.Graph V} {v : V} {n : Nat}

variable {x y : V} {K : Region V}

def rejoin (f : Wood V) (ys : List V) (y x : V) :=
  replace f (fun v => decide (v ∈ ys)) y x

theorem rejoin_eq (f : Wood V) (ys : List V) (y x : V) :
    (rejoin f ys y x).graph = relink f.graph (members ys) y x :=
  replacement (fun _ => decide_eq_true_iff)

/-- Protect y to locate the branch. Peel the other side after relinking,
then finish the pruning inside the protected side in the original graph. -/
def rotate (I : Instance V) (f : Wood V) (bs ps : List (V → Bool)) (xs : List V) (x y : V) :
    Wood V × List V :=
  let ys := survivors f (protecting ps y) xs
  let g := rejoin f ys y x
  (g, plan I g bs (avoiding ps ys) xs ++ plan I f bs ps ys)

theorem rotate_ok (I : Instance V) (h : Lists T bs ps)
    (safe : Safe T v) (root : members xs v)
    (tree : Forest f.graph (members xs)) (conn : Connected f.graph (members xs) full)
    (blocks : Compatible T f.graph (members xs))
    (ux : members xs x) (uy : members xs y)
    (stable : Stable T (plus f.graph x y) (members xs))
    (exposed : ∃ D, (protect T y).rule D ∧ Leaf f.graph (members xs) D)
    (run : Blocks T f.graph (members xs) K) (last : Stable T f.graph K) :
    let g := (rotate I f bs ps xs x y).1
    let vs := (rotate I f bs ps xs x y).2
    (∀ ⦃i j⦄, g.graph.edge i j → (plus f.graph x y).edge i j) ∧
      Forest g.graph (members xs) ∧ Connected g.graph (members xs) full ∧
      Order (Charged T f.graph g.graph (members xs)) (members xs) K vs := by
  let U := members xs
  let ys := survivors f (protecting ps y) xs
  let J := members ys
  let g := rejoin f ys y x
  have ge : g.graph = relink f.graph J y x := rejoin_eq ..
  have sy : Safe (protect T y) y := fun _ d => d.2
  have mark := plus_mark stable
  have live : Live (protect T y) f.graph U :=
    ⟨tree,conn,fun d b s => blocks d.1 b s,mark.chain⟩
  obtain ⟨pre,core⟩ := survivors_ok f xs (h.protectedBy y).2
  have jy := pre.root sy uy
  have jr := pre.root (r := v) (fun _ d => safe d.1) root
  have ju := pre.sub
  obtain ⟨nx,⟨p,q,old⟩⟩ : ¬ J x ∧ Leaf f.graph U J := by
    rcases pre.branch live sy uy mark with eq | h'
    · obtain ⟨D,d,e⟩ := exposed
      exact (core d (eq ▸ e)).elim
    · exact h'
  have cut : Exit g.graph U J y x := by rw [ge]; exact relink_exit _ uy ux jy nx
  have same : InsideEq f.graph g.graph U J := by rw [ge]; exact relink_inside _ _ jy nx
  have newTree := relink_forest tree cut same
  have newConn := relink_connected ⟨p,q,old⟩ conn cut same
  have marker : Marked (off T J) g.graph U q := by rw [ge]; exact rotated_mark stable old
  have newLive : Live (off T J) g.graph U := by
    refine ⟨newTree,newConn,?_,marker.chain⟩
    intro D B d b s
    exact same.conn (blocks d.1 b s)
      (fun _ _ _ _ l r' => iff_of_false (d.2 (s l)) (d.2 (s r')))
  have cv : ∀ w, U w → ¬ J w → Covered T J w := by
    intro w uw nw
    obtain ⟨D,d,dw,sep⟩ := pre.cover uw nw
    exact ⟨D,d.1,dw,sep⟩
  obtain ⟨first,done⟩ := plan_ok I g xs (h.off ys)
  have eq := phase_end I.vertices I.complete newLive cut ju cv first.blocks done
  rw [eq] at first
  have firstSteps := first.track newLive root (fun _ d => safe d.1)
    old.1.2.1 marker
  have cj := pre.connected conn
  have cg := first.blocks.connected newConn
  have sg : Stable (protect T y) g.graph J := by
    intro D d e
    exact core d (e.transfer (fun _ _ ji jj _ _ =>
      (same (ju ji) (ju jj) (iff_of_true ji jj)).symm))
  have phase := phase_marks old same safe jr cg sg cut firstSteps (fun _ h => h) newConn
  have markJ : Marked T f.graph J y := fun _ a l =>
    Classical.byContradiction (fun ny => core ⟨a,ny⟩ l)
  have liveJ : Live T f.graph J :=
    ⟨tree.restrict ju,cj,fun d b s => pre.connected (blocks d b s),markJ.chain⟩
  obtain ⟨second,sl⟩ := plan_ok I f ys h
  have eq' := run.unique (pre.extend second.blocks) conn root safe last sl
  rw [← eq'] at second
  have phase' := after_phase same ju cv (second.order liveJ jr safe)
  refine ⟨?_,newTree,newConn,?_⟩
  · change ∀ ⦃i j⦄, g.graph.edge i j → _
    rw [ge]
    rintro i j (⟨_,e⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact .inl e
    · exact .inr (.inr ⟨rfl,rfl⟩)
    · exact .inr (.inl ⟨rfl,rfl⟩)
  · apply (phase.thenDo phase').inherit (G := g.graph) (M := U) ⟨fun _ t => t,fun _ t => t⟩
    rintro R i kept ⟨S,d,span⟩
    exact ⟨⟨S,d,kept.1,fun p c => exchange_degree ⟨_,_,old⟩ same newTree newConn kept d span p c⟩,
      d.leaf⟩

end Wood

end Orienteering.Growth.Param
