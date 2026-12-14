import Orienteering.SeriesMoves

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

namespace Series
open Virtual Return
variable {l r limit η τ δ : Rat} {H' H₀ H₁ ds qs : Pairs V} {us ws : V → List (Atom V)} {m n k : Nat} {js : List Job} {rs ls : List V} {hs : List (Pairs V)}


variable {ms : Moves V}

abbrev atPlan (I : Instance V) (A : V → Bool) (b : Plan V) (l : Rat) (p : V → Bool) (H : Pairs V) :=
  ordinaryAt I A (reroute b H) l (inBlock I p)

structure Stage (I : Instance V) (A : V → Bool) (b : Plan V) (l t : Rat)
    (us : V → List (Atom V)) (zs : List V) (p : V → Bool)
    (ms : Moves V) (slot : DP.Slot V) : Prop where
  nonneg : 0 ≤ l
  pos : 0 ≤ t
  ledger : Ledger I A l (run I A l).periods (run I A l).last us
  incl : ∀ z, A z = true → z ∈ route b.x b.y zs
  listed : p ∈ blockList I (run I A l).periods (run I A l).last
  cut : minimalAt I A b l t zs (inBlock I p)
  target : slot.target = reward I b.x b.y zs
  base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x))
  items : offers I A b l ms ⊆ slot.menu

variable (c : Stage I A b l t us zs p ms slot)

include c in
theorem Stage.edge (m : (H,H') ∈ ms) (d : Paid I A b l t us anchors zs β W L R τ H H') :
    Bridge slot (4*l) τ (atPlan I A b l p H) (atPlan I A b l p H') ∧
    Bridge slot (4*l) τ (atPlan I A b l p H') (atPlan I A b l p H) := by
  obtain ⟨x,y,op⟩ := d.add
  obtain ⟨δ,nonneg,rise,bound⟩ := d.cost
  have eq := d.new.merged.rep (op.eq.2 (Virtual.join I (seed I H) x y))
  have items : Restricted.change (reroute b H) H' I (run I A l).periods (run I A l).last
      (inBlock I p) ⊆ slot.menu := by
    intro e mem
    exact c.items (List.mem_flatMap.mpr ⟨(H,H'),m,List.mem_flatMap.mpr ⟨p,c.listed,mem⟩⟩)
  have step := from_menu (b := reroute b H) op c.nonneg c.pos nonneg d.old.merged d.new.merged
    eq rise c.ledger d.old.suit d.new.suit d.old.paths d.new.paths c.incl c.cut c.target c.base items
  exact ⟨raise_price step.1 (fun _ e => e) rfl (Rat.add_le_add_left.mpr bound),
    raise_price step.2 (fun _ e => e) rfl (Rat.add_le_add_left.mpr bound)⟩

include c in
theorem Stage.bridge (d : Through (Paid I A b l t us anchors zs β W L R τ) ms H H') :
    Bridge slot (4*l) τ (atPlan I A b l p H) (atPlan I A b l p H') ∧
    Bridge slot (4*l) τ (atPlan I A b l p H') (atPlan I A b l p H) := by
  induction d with
  | stay => exact ⟨.stop _,.stop _⟩
  | step m h => exact c.edge m h
  | rev _ h => exact h.symm
  | trans _ _ a b => exact ⟨a.1.append b.1,b.2.append a.2⟩


end Series

end Restricted

end Orienteering.Growth.Completion
