import Orienteering.LandmarkCutoff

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

namespace Joint
open Classical Virtual
noncomputable section
variable {H' K : Pairs V} {ls ms vs' : List V} {δ : Rat}
  {h : History I A lam fs s} {P : Region V → Prop} {k : Nat}

/-- A credit can be used if each charged cell reaches a permanent
vertex in an uncharged cell. The map name records the components
after contracting both the cells and the prescribed edges. -/
structure Claim (I : Instance V) [DecidableEq V] (A : V → Bool) (H : Pairs V)
    (P : Region V → Prop) : Prop where
  paths : Anchored I A H I.vertices
  edge : ∀ D, P D → ∃ x y, D x ∧ ¬ D y ∧ (seed I H).name x = (seed I H).name y
  live : ∀ (q : State V) (name : V → V),
    (∀ ⦃x y⦄, q.rep x = q.rep y → name x = name y) →
    (∀ ⦃x y⦄, (seed I H).name x = (seed I H).name y → name x = name y) →
    ∀ v, P (q.cell v) → ∃ z, A z ∧ ¬ P (q.cell z) ∧ name v = name z

def amount (P : Region V → Prop) (D : Region V) : Rat := if P D then 1 else 0

def keep (q : State V) (P : Region V → Prop) (F : Region V) :=
  (groups q F true).filter fun D => decide (¬ P D)

theorem Claim.touched (c : Claim I A H P) (hit : P D) : hits (onPath H) D := by
  obtain ⟨x,y,dx,dy,con⟩ := c.edge D hit
  exact ⟨x,incident con (fun e => dy (e ▸ dx)),dx⟩

theorem extend (p : Anchored I A H anchors) : Anchored I A H I.vertices := by
  intro v m
  obtain ⟨z,_,yes,eq⟩ := p _ m
  exact ⟨z,I.complete z,yes,eq⟩

theorem Claim.insert (c : Claim I A H P) (op : Insert I A H H' x y)
    (next : Anchored I A H' anchors) : Claim I A H' P := by
  have lift : ∀ ⦃a b⦄, (seed I H).name a = (seed I H).name b →
      (seed I H').name a = (seed I H').name b :=
    fun _ _ eq => op.eq.2 (old_skip I _ x y eq)
  refine ⟨extend next,?_,?_⟩
  · intro D m
    obtain ⟨a,b,u,v,eq⟩ := c.edge D m
    exact ⟨a,b,u,v,lift eq⟩
  exact fun q f a r => c.live q f a (fun _ _ e => r (lift e))

theorem no_credit (le : Later q s) (m : Merged q H) (c : Claim I A H P) (t : Rat) :
    period s t (amount P) = 0 := by
  refine Eq.trans (congr_total _ ?_) (sum_zero _)
  intro r _
  have no : ¬ P (s.cell r) := by
    intro hit
    obtain ⟨x,y,dx,dy,e⟩ := c.edge _ hit
    exact dy ((le (m.rep e)).symm.trans dx)
  rw [amount,if_neg no,Rat.zero_mul]

end
end Joint

end Restricted

end Orienteering.Growth.Completion
