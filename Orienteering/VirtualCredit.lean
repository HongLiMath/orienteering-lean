import Orienteering.VirtualAfter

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

namespace Virtual
variable {H' : Pairs V} {u : V} {X : Region V} {c δ δ' a d e : Rat}


theorem incident (eq : (seed I H).name x = (seed I H).name y) (ne : x ≠ y) :
    onPath H x := by
  obtain ⟨u,v,⟨_,_,m,_,e⟩,_⟩ := (seed_valid I H).connected x (one x)
    x y trivial rfl trivial eq.symm rfl (Ne.symm ne)
  exact (show u = x from m) ▸ used e

theorem Insert.credits (p : Insert I A H H' x y) (paths : Anchored I A H anchors) (D : Region V) :
    credit H anchors D → credit H' anchors D := by
  rintro ⟨⟨z,m,k⟩,none⟩
  obtain ⟨r,mr,_,eq⟩ := paths z m
  have ne : z ≠ r := fun h => none ⟨r,mr,h ▸ k⟩
  exact ⟨⟨z,incident (p.eq.2 (old_skip I _ x y eq)) ne,k⟩,none⟩

theorem Insert.price (p : Insert I A H H' x y) (hist : History I A lam fs s)
    (paths : Anchored I A H anchors) :
    prices fs (unit H anchors) ≤ prices fs (unit H' anchors) := by
  apply compare_sum
  intro f m
  apply compare_sum
  intro v _
  have nn : 0 ≤ f.before.increase f.move.1 v := by
    have := (hist.snapshot m).delay
    unfold State.increase
    split <;> grind
  apply Rat.mul_le_mul_of_nonneg_right _ nn
  have imp := p.credits paths (f.before.cell v)
  unfold unit
  split <;> split <;> grind

def reroute (b : Plan V) (H' : Pairs V) := {b with H := H'}

theorem Insert.extra (p : Insert I A b.H H' x y) (hist : History I A lam fs s)
    (paths : Anchored I A b.H anchors)
    (rise : total (Discount.metric I) H' ≤ total (Discount.metric I) b.H + δ)
    (rows : V → List (Atom V)) (zs : List V) (W : Rat) (L R : Discount.Gap.Slot V → Rat) :
    Completion.extra (reroute b H') I fs rows zs anchors W L R 0 ≤
      Completion.extra b I fs rows zs anchors W L R 0 + δ := by
  have le := p.price hist paths
  simp only [Completion.extra,Plan.change,reroute]
  grind


end Virtual

end Orienteering.Growth.Completion
