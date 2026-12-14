import Orienteering.VirtualMenu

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


theorem insert_quota (p : Insert I A b.H H' x y) (nonneg : 0 ≤ lam) (pos : 0 ≤ t) (nn : 0 ≤ δ)
    (closed : ∀ e ∈ b.H, (sample I A lam t).rep e.1 = (sample I A lam t).rep e.2)
    (eq : (sample I A lam t).rep x = (sample I A lam t).rep y)
    (rise : total (Discount.metric I) H' ≤ total (Discount.metric I) b.H + δ)
    (suit : Suitable I A b β W L R) (next : Suitable I A (reroute b H') β W L R)
    (paths : Anchored I A b.H anchors) (more : Anchored I A H' anchors)
    (incl : ∀ z, A z = true → z ∈ route b.x b.y zs) :
    let fs := (run I A lam).periods
    let ls := menu b H' I A lam
    let old := value I (keep I b.H fs)
    let new := value I (keep I H' fs)
    ls.length ≤ I.vertices.length + I.vertices.length * (2*I.vertices.length) ∧
    ∃ rows, Ledger I A lam fs (run I A lam).last rows ∧
      ∀ q, (old < q ∧ q ≤ new) ∨ (new < q ∧ q ≤ old) →
        ∃ e ∈ ls, q ≤ e.credit ∧ e.credit ≤ value I (e.emit ++ [b.y]) ∧
          e.cost ≤ 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)) +
            4*lam*(q - reward I b.x b.y zs) +
            extra b I fs rows zs anchors W L R 0 + δ + 2*t := by
  have spec := menu_size p nonneg suit.fixed
  obtain ⟨rs,l⟩ := (record I A nonneg).1.ledger
  refine ⟨spec.1,rs,l,?_⟩
  let empty : DP.Arc V := ⟨b.i,b.j,[],0,0,0⟩
  let r := reward I b.x b.y zs
  let budget := 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x))
  let slot : DP.Slot V := ⟨r,budget,empty,empty,menu b H' I A lam⟩
  obtain ⟨a,c⟩ := insert_bridge (slot := slot) p nonneg pos nn closed eq rise l suit next
    paths more incl rfl rfl (fun _ m => m)
  intro q hit
  have pos' : 0 ≤ 4*lam := by grind
  have witness : ∃ e ∈ menu b H' I A lam, q ≤ e.credit ∧
      e.cost ≤ budget + 4*lam*(q-r) +
        (extra b I (run I A lam).periods rs zs anchors W L R 0 + δ + 2*t) :=
    hit.elim (fun h => a.cross pos' h.1 h.2) (fun h => c.cross pos' h.1 h.2)
  obtain ⟨e,m,v,w⟩ := witness
  refine ⟨e,m,v,spec.2 e m,?_⟩
  unfold budget r at w
  grind


end Virtual

end Orienteering.Growth.Completion
