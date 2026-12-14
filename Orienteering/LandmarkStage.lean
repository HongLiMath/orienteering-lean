import Orienteering.LandmarkSequence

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

namespace Landmarks
open Discount Discount.Landmark
variable {z₀ : Zone V} {α : Rat}

structure Realized (I : Instance V) [DecidableEq V] (A : V → Bool) (b : Plan V) (q : State V)
    (anchors : List V) (β W : Rat) (L R : Gap.Slot V → Rat) (H : Pairs V) : Prop where
  merged : Merged q H
  paths : Anchored I A H anchors
  suit : Priced I A (reroute b H) β W L R

def Fits (I : Instance V) [DecidableEq V] (A : V → Bool) (b : Plan V) (l t : Rat)
    (anchors : List V) (z : Zone V) (β W : Rat) (L R : Gap.Slot V → Rat) :=
  ∀ H, Loops.Extra I A anchors (accepts z.allowed) H →
    Realized I A b (sample I A l t) anchors β W L R H

variable (c : Stage I A b l t us zs p ms slot)
    (area : Fits I A b l t anchors z₀ β W L R)
    (rate : baseCost b I (run I A l).periods us zs L R + W + 6*t - α ≤ τ)

include c area rate in
theorem edge (m : (H,H') ∈ ms)
    (d : Landmark.Step I A (run I A l).periods anchors z₀ α H H') :
    Bridge slot (4*l) τ (atPlan I A b l p H) (atPlan I A b l p H') ∧
    Bridge slot (4*l) τ (atPlan I A b l p H') (atPlan I A b l p H) := by
  obtain ⟨δ,nonneg,op',left,right⟩ := d
  have old := area _ left.extra
  have new := area _ right.extra
  obtain ⟨x,y,op⟩ := op'.global
  obtain ⟨P,paid,saved⟩ := left.saving
  have bound : Joint.bill (reroute b H) I (run I A l).periods us zs P W L R 0 0 t + δ ≤ τ := by
    unfold baseCost at rate
    simp only [Joint.bill,Plan.change,reroute]
    grind
  have eq := new.merged.rep (op.eq.2 (Virtual.join I (seed I H) x y))
  have items : Restricted.change (reroute b H) H' I (run I A l).periods (run I A l).last
      (inBlock I p) ⊆ slot.menu := by
    intro e mem
    exact c.items (List.mem_flatMap.mpr ⟨(H,H'),m,List.mem_flatMap.mpr ⟨p,c.listed,mem⟩⟩)
  have step := Joint.from_menu (b := reroute b H) op c.nonneg c.pos nonneg old.merged new.merged
    eq op'.2 c.ledger old.suit new.suit paid new.paths c.incl c.cut c.target c.base items
  exact ⟨raise_price step.1 (fun _ e => e) rfl (Rat.add_le_add_left.mpr bound),
    raise_price step.2 (fun _ e => e) rfl (Rat.add_le_add_left.mpr bound)⟩

include c area rate in
theorem bridge (d : Through (Landmark.Step I A (run I A l).periods anchors z₀ α) ms H H') :
    Bridge slot (4*l) τ (atPlan I A b l p H) (atPlan I A b l p H') ∧
    Bridge slot (4*l) τ (atPlan I A b l p H') (atPlan I A b l p H) := by
  induction d with
  | stay => exact ⟨.stop _,.stop _⟩
  | step m h => exact edge c area rate m h
  | rev _ h => exact h.symm
  | trans _ _ a b => exact ⟨a.1.append b.1,b.2.append a.2⟩

end Landmarks
end Series
end Restricted
end Orienteering.Growth.Completion
