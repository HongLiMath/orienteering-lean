import Orienteering.VirtualCredit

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


def menu (b : Plan V) (H' : Pairs V) (I : Instance V) (A : V → Bool) (lam : Rat) :=
  let r := run I A lam
  before b I H' r.periods r.last ++ after (reroute b H') I b.H r.periods r.last

theorem le_promoted (p : Insert I A H H' x y) (hist : History I A lam fs s)
    (fixed : A z = true) (span : ∀ w, s.rep w = s.rep z)
    (loss : Lost (guarded hist.hierarchy H') (finish I H fs).graph (finish I H' fs).graph u v) :
    value I (keep I H fs) ≤ value I (promoted I H H' fs) ∧
    value I (keep I H' fs) ≤ value I (promoted I H H' fs) := by
  have l := pruned hist H
  have r := pruned hist H'
  have a := (promoted_spec hist H H').1
  have safe : Safe (guarded hist.hierarchy H') z := fun _ d => hist.safe fixed d.1
  have k := transfer loss a trivial safe (tree hist H' span).spanning
  simp only [Strip.same_value]
  exact ⟨rewardSet_mono I (a.preserve (fun _ _ => trivial) (l.fixed fixed) safe
    (l.connected span) (fun _ d => l.stable ((p.rule_iff hist _).mp d).1)
      (fun _ _ _ _ m => m)),
    rewardSet_mono I (k.preserve (fun _ _ => trivial) (r.fixed fixed) safe
      (r.connected span) r.stable (fun _ _ _ _ m => m))⟩

/-- One menu for either direction of the change. The reference prices
for all discounts are those of the original path collection. -/
theorem insert_bridge (p : Insert I A b.H H' x y) (nonneg : 0 ≤ lam) (pos : 0 ≤ t) (nn : 0 ≤ δ)
    (closed : ∀ e ∈ b.H, (sample I A lam t).rep e.1 = (sample I A lam t).rep e.2)
    (eq : (sample I A lam t).rep x = (sample I A lam t).rep y)
    (rise : total (Discount.metric I) H' ≤ total (Discount.metric I) b.H + δ)
    (l : Ledger I A lam (run I A lam).periods (run I A lam).last rows)
    (suit : Suitable I A b β W L R) (next : Suitable I A (reroute b H') β W L R)
    (paths : Anchored I A b.H anchors) (more : Anchored I A H' anchors)
    (incl : ∀ z, A z = true → z ∈ route b.x b.y zs)
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : menu b H' I A lam ⊆ slot.menu) :
    let fs := (run I A lam).periods
    let old := value I (keep I b.H fs)
    let new := value I (keep I H' fs)
    let bill := extra b I fs rows zs anchors W L R 0 + δ + 2*t
    Bridge slot (4*lam) bill old new ∧ Bridge slot (4*lam) bill new old := by
  have hist := (record I A nonneg).1
  have span := Growth.connected I nonneg suit.fixed
  obtain ⟨u,v,loss,early⟩ := locate p nonneg pos closed eq
  obtain ⟨left,right⟩ := le_promoted p hist suit.fixed span loss
  have a := (before_bridge p hist l suit span paths incl target base
    (fun _ m => items (List.mem_append.mpr (.inl m)))).2
  have c := after_bridge (H := b.H) hist l pos next span more incl loss (deadline nonneg pos early)
    target base (fun _ m => items (List.mem_append.mpr (.inr m)))
  have ub := p.extra hist paths rise rows zs W L R
  exact ⟨join_bridges (raise a (by grind)) (.decrease right (.stop _)),
    join_bridges (raise c (by grind)) (.decrease left (.stop _))⟩

theorem menu_size (p : Insert I A b.H H' x y) (nonneg : 0 ≤ lam) (fixed : A b.x = true) :
    (menu b H' I A lam).length ≤ I.vertices.length + I.vertices.length * (2*I.vertices.length) ∧
    ∀ e ∈ menu b H' I A lam, e.credit ≤ value I (e.emit ++ [b.y]) := by
  have hist := (record I A nonneg).1
  have span := Growth.connected I nonneg fixed
  obtain ⟨_,ord⟩ := p.promote hist fixed span
  have a := b.entries_size I (run I A lam).periods (promoted I b.H H' (run I A lam).periods)
    (Wood.plan I (finish I b.H (run I A lam).periods)
      (blockList I (run I A lam).periods (run I A lam).last)
      (rules b.H (run I A lam).periods) (promoted I b.H H' (run I A lam).periods))
  have c := after_size (reroute b H') I b.H (run I A lam).periods (run I A lam).last
  constructor
  · dsimp only [menu,before]
    rw [List.length_append,a.1]
    exact Nat.add_le_add (ord.length I) c.1
  intro e m
  rcases List.mem_append.mp m with e1 | e2
  · exact (a.2 e e1).1
  exact c.2 e e2


end Virtual

end Orienteering.Growth.Completion
