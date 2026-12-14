import Orienteering.RestrictedList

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

variable {h : History I A lam fs s}

theorem change_quota (p : Insert I A b.H H' x y) (nonneg : 0 ≤ lam) (pos : 0 ≤ t) (nn : 0 ≤ δ)
    (closed : Merged (sample I A lam t) b.H) (merged : Merged (sample I A lam t) H')
    (eq : (sample I A lam t).rep x = (sample I A lam t).rep y)
    (rise : total (Discount.metric I) H' ≤ total (Discount.metric I) b.H + δ)
    (suit : Suitable I A b β W L R) (next : Suitable I A (reroute b H') β W L R)
    (paths : Anchored I A b.H anchors) (more : Anchored I A H' anchors)
    (incl : ∀ z, A z = true → z ∈ route b.x b.y zs) :
    let fs := (run I A lam).periods
    let table := candidatesFor I b H' fs (run I A lam).last
    table.length ≤ cap I.vertices.length ∧
    ∃ ls rows, Truncation (Block fs (run I A lam).last)
        (enlarge A (sample I A lam t) (vertices b.x b.y zs)) (members ls) ∧
      Ledger I A lam fs (run I A lam).last rows ∧
      let old := value I (clip I b.H fs ls)
      let new := value I (clip I H' fs ls)
      ∀ q, (old < q ∧ q ≤ new) ∨ (new < q ∧ q ≤ old) →
        ∃ e ∈ table, q ≤ e.credit ∧ e.credit ≤ value I (e.emit ++ [b.y]) ∧
          e.cost ≤ 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)) +
            4*lam*(q - reward I b.x b.y zs) +
            bill b I fs rows zs anchors W L R 0 0 t + δ := by
  have hist := (record I A nonneg).1
  have spec := candidates_size hist b H'
  obtain ⟨rs,l⟩ := hist.ledger
  obtain ⟨mask,mem,cut⟩ := selected hist (Growth.connected I nonneg suit.fixed) suit.fixed
    (sample I A lam t) (vertices b.x b.y zs)
  refine ⟨spec.1,_,rs,cut,l,?_⟩
  let empty : DP.Arc V := ⟨b.i,b.j,[],0,0,0⟩
  let r := reward I b.x b.y zs
  let budget := 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x))
  let slot : DP.Slot V := ⟨r,budget,empty,empty,candidatesFor I b H' (run I A lam).periods (run I A lam).last⟩
  obtain ⟨a,c⟩ := from_menu (slot := slot) p nonneg pos nn closed merged eq rise l suit next
    paths more incl cut rfl rfl (fun _ m => List.mem_flatMap.mpr ⟨mask,mem,m⟩)
  dsimp only
  intro q hit
  have pos' : 0 ≤ 4*lam := by grind
  have witness : ∃ e ∈ candidatesFor I b H' (run I A lam).periods (run I A lam).last, q ≤ e.credit ∧
      e.cost ≤ budget + 4*lam*(q-r) +
        (bill b I (run I A lam).periods rs zs anchors W L R 0 0 t + δ) :=
    hit.elim (fun h => a.cross pos' h.1 h.2) (fun h => c.cross pos' h.1 h.2)
  obtain ⟨e,m,v,w⟩ := witness
  refine ⟨e,m,v,spec.2 e m,?_⟩
  unfold budget r at w
  grind




end Restricted

end Orienteering.Growth.Completion
