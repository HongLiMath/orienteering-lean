import Orienteering.VirtualQuota
import Orienteering.TruncationRate
import Orienteering.TruncationPay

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


/-- Restricting a tree to a connected subtree preserves the
connectivity of every other subtree, including the groups formed by
the virtual edges. Remove entire branches outside B one at a time. -/
theorem intersection (I : Instance V) (tree : f.Tree) (cb : Connected f.graph full B)
    (cd : Connected f.graph full D) : Connected f.graph B D := by
  by_cases live : ∃ x, B x
  · obtain ⟨x,hx⟩ := live
    suffices aux : ∀ n U, Prune.Sub B U → Connected f.graph U full →
        Connected f.graph U D → number I.vertices U ≤ n → Connected f.graph B D from
      aux _ full (fun _ _ => trivial) tree.spanning cd (Nat.le_refl _)
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro U sub cu du size
      by_cases out : ∃ y, U y ∧ ¬ B y
      · obtain ⟨y,uy,by'⟩ := out
        obtain ⟨p,q,⟨up,uq,bp,bq,e⟩,_⟩ := cu B x y (sub hx) trivial uy trivial hx by'
        have cut := tree.cut I (f.graph.symm e)
        let S := Wood.side I f q p
        have dis : Away S B := by
          intro v sv bv
          exact bq (cut.hits cb trivial bv sv trivial bp cut.1.2.2.2.1).1
        have smaller : number I.vertices (rest U S) < number I.vertices U :=
          number_strict I.vertices (fun _ m => m.1) (I.complete q) uq (fun h => h.2 cut.1.2.2.1)
        have inside := Wood.restrict_exit cut uq up
        exact ih _ (show number I.vertices (rest U S) < n by omega) (rest U S)
          (fun _ m => ⟨sub m,fun h => dis h m⟩) (cu.remove inside) (du.remove inside) (Nat.le_refl _)
      have eq : U = B := by
        funext v
        exact propext ⟨fun m => Classical.byContradiction fun no => out ⟨v,m,no⟩,fun m => sub m⟩
      exact eq ▸ du
  exact fun _ a _ ba => (live ⟨a,ba⟩).elim

theorem fixed_cell (h : History I A lam fs s) (inside : Prune.Sub (onPath H) (s.cell x)) :
    (finish I H fs).part x = s.cell x := by
  funext v
  apply propext
  refine ⟨fun eq => ?_,fun mem => joins h H mem⟩
  refine Wood.monochrome (valid I H fs) s.rep ?_ eq
  intro i j e
  rcases Wood.origins e with a | b
  · exact Eq.trans (inside (used a)) (Eq.symm (inside (used ((seed I H).graph.symm a))))
  exact h.internal_edge b

theorem contains (h : History I A lam fs s) (d : Block fs s D)
    (sub : Prune.Sub (onPath H) D) : Connected (finish I H fs).graph full D := by
  rcases d with ⟨a,m,v,rfl⟩ | ⟨v,rfl⟩
  · obtain ⟨pre,post,eq,hp⟩ := prefix_history h m
    have c := persists I H pre post v
    rw [fixed_cell hp sub,← eq] at c
    exact c
  have c := (valid I H fs).connected v
  rw [fixed_cell h sub] at c
  exact c


end Restricted

end Orienteering.Growth.Completion
