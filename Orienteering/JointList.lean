import Orienteering.JointBoth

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
  {h : History I A lam fs s} {P : Region V → Prop}

theorem from_menu (p : Insert I A b.H H' x y) (nonneg : 0 ≤ lam) (pos : 0 ≤ t) (nn : 0 ≤ δ)
    (merged : Merged (sample I A lam t) b.H)
    (more : Merged (sample I A lam t) H')
    (eq : (sample I A lam t).rep x = (sample I A lam t).rep y)
    (rise : total (Discount.metric I) H' ≤ total (Discount.metric I) b.H + δ)
    (l : Ledger I A lam (run I A lam).periods (run I A lam).last rows)
    (suit : Priced I A b β W L R) (next : Priced I A (reroute b H') β W L R)
    (paths : Claim I A b.H P) (newPaths : Anchored I A H' anchors)
    (incl : ∀ z, A z = true → z ∈ route b.x b.y zs)
    (cut : Truncation (Block (run I A lam).periods (run I A lam).last)
      (enlarge A (sample I A lam t) (vertices b.x b.y zs)) (members ls))
    (target : slot.target = reward I b.x b.y zs)
    (base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x)))
    (items : change b H' I (run I A lam).periods (run I A lam).last ls ⊆ slot.menu) :
    let fs := (run I A lam).periods
    let old := value I (clip I b.H fs ls)
    let new := value I (clip I H' fs ls)
    let fee := bill b I fs rows zs P W L R 0 0 t + δ
    Bridge slot (4*lam) fee old new ∧ Bridge slot (4*lam) fee new old := by
  have k : Terms (record I A nonneg).1 (sample I A lam t) t b ls zs P rows β W L R slot :=
    ⟨l,clock I A nonneg pos,suit,Growth.connected I nonneg suit.fixed,paths,merged,incl,cut,target,base⟩
  obtain ⟨u,v,loss,on⟩ := locate p nonneg pos merged eq
  exact k.both p next newPaths more loss on nn rise items

end
end Joint

end Restricted

end Orienteering.Growth.Completion
