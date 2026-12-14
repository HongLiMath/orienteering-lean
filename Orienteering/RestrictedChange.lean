import Orienteering.RestrictedMenu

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


theorem Terms.second (k : Terms h q t b ls zs anchors rows β W L R slot)
    (loss : Lost (guarded h.hierarchy b.H) (finish I H fs).graph (finish I b.H fs).graph u v)
    (on : OnTime A b.H q v)
    (items : I.vertices.flatMap (phases b I fs s (peak I H b.H fs ls)) ⊆ slot.menu) :
    value I (clip I b.H fs ls) ≤ value I (peak I H b.H fs ls) ∧
    Bridge slot (4*lam) (bill b I fs rows zs anchors W L R 0 0 t)
      (value I (clip I b.H fs ls)) (value I (peak I H b.H fs ls)) := by
  have lists : Wood.Lists (guarded h.hierarchy b.H) (blockList I fs s) (rules b.H fs) :=
    ⟨(blockList_ok h).1,describes h b.H⟩
  have safe : Safe (guarded h.hierarchy b.H) b.x := fun _ r => h.safe k.path.fixed r.1
  obtain ⟨cut,done⟩ := Wood.survivors_ok (finish I H fs) ls (describes h b.H)
  obtain ⟨z,choice,tr,one,second,two⟩ := two_orders I lists safe
    (k.dom.fixed k.path.fixed) (tree h b.H k.span) (conn h k.dom k.cut.block)
    (compatible_at h k.dom k.cut.block k.span) loss cut done
  have early : OnTime A b.H q z := by
    rcases choice with rfl | rfl
    · exact on
    exact ⟨_,.inl k.path.fixed,rfl⟩
  have available : phases b I fs s (peak I H b.H fs ls) z ⊆ slot.menu :=
    fun _ m => items (List.mem_flatMap.mpr ⟨z,I.complete z,m⟩)
  dsimp only [phases,toward,peak] at available
  rw [List.take_of_length_le (one.length I),List.take_of_length_le (two.length I)] at available
  have alloc := guarded_allocation _ b.H (k.ledger.allocation h k.comparison)
  obtain ⟨a,c⟩ := k.cross (T := protect (guarded h.hierarchy b.H) z) z early (fun _ r d => ⟨r,d⟩) (fun _ d => safe d.1) k.cut.block
    (protected_allocation alloc z) tr one second (fun _ m => available (List.mem_append.mpr (.inl m)))
  obtain ⟨d,e⟩ := k.plain second two (fun _ m => available (List.mem_append.mpr (.inr m)))
  exact ⟨Rat.le_trans d a,join_bridges e c⟩

theorem Terms.both (k : Terms h q t b ls zs anchors rows β W L R slot)
    (p : Insert I A b.H H' x y)
    (next : Suitable I A (reroute b H') β W L R)
    (more : Anchored I A H' anchors) (merged : Merged q H')
    (loss : Lost (guarded h.hierarchy H') (finish I b.H fs).graph (finish I H' fs).graph u v)
    (on : OnTime A H' q v) (nn : 0 ≤ δ)
    (rise : total (Discount.metric I) H' ≤ total (Discount.metric I) b.H + δ)
    (items : change b H' I fs s ls ⊆ slot.menu) :
    let low := value I (clip I b.H fs ls)
    let high := value I (clip I H' fs ls)
    let fee := bill b I fs rows zs anchors W L R 0 0 t + δ
    Bridge slot (4*lam) fee low high ∧ Bridge slot (4*lam) fee high low := by
  have right : Terms h q t (reroute b H') ls zs anchors rows β W L R slot :=
    ⟨k.ledger,k.clock,next,k.span,more,merged,k.comparison,k.cut,k.target,k.base⟩
  obtain ⟨l,a⟩ := k.first p (fun _ m => items (List.mem_append.mpr (.inl m)))
  obtain ⟨r,c⟩ := right.second (H := b.H) loss on (fun _ m => items (List.mem_append.mpr (.inr m)))
  have price := p.price h k.reps
  have ub : bill (reroute b H') I fs rows zs anchors W L R 0 0 t ≤
      bill b I fs rows zs anchors W L R 0 0 t + δ := by
    simp only [bill,Plan.change,reroute]
    grind
  exact ⟨join_bridges (raise a (by grind)) (.decrease r (.stop _)),
    join_bridges (raise c ub) (.decrease l (.stop _))⟩


end Restricted

end Orienteering.Growth.Completion
