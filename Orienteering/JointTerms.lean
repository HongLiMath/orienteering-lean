import Orienteering.JointBridge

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

structure Terms (h : History I A lam fs s) (q : State V) (t : Rat) (b : Plan V)
    (ls zs : List V) (P : Region V → Prop) (rows : V → List (Atom V)) (β W : Rat)
    (L R : Discount.Gap.Slot V → Rat) (slot : DP.Slot V) : Prop where
  ledger : Ledger I A lam fs s rows
  clock : Clock fs q t
  path : Priced I A b β W L R
  span : ∀ j, s.rep j = s.rep b.x
  reps : Claim I A b.H P
  merged : Merged q b.H
  comparison : ∀ z, A z = true → z ∈ route b.x b.y zs
  cut : Truncation (Block fs s) (enlarge A q (vertices b.x b.y zs)) (members ls)
  target : slot.target = reward I b.x b.y zs
  base : slot.base = 2*(length I b.x b.y zs - (I.d b.a b.y - I.d b.a b.x))

variable (k : Terms h q t b ls zs P rows β W L R slot)
include k

theorem Terms.dom : Domain A q b.H (vertices b.x b.y zs) (members ls) :=
  domain k.cut.sub k.merged k.reps.paths

theorem Terms.cross (u : V) (on : OnTime A b.H q u)
    (covered : ∀ D, (guarded h.hierarchy b.H).rule D → ¬ D u → T.rule D)
    (safe : Safe T b.x) (bl : T.block (members ls))
    (alloc : Allocation I T (vertices b.x b.y zs) rows lam 0)
    (tr : Blocks T (finish I b.H fs).graph (members ls) (members ys))
    (ord : Wood.Order (Charged T (finish I b.H fs).graph (finish I b.H fs).graph (members ys))
      (members ys) (members ms) vs)
    (done : Blocks (guarded h.hierarchy b.H) (finish I b.H fs).graph (members ls) (members ms))
    (items : b.entries I fs ys vs ⊆ slot.menu) :
    value I ms ≤ value I ys ∧
    Bridge slot (4*lam) (bill b I fs rows zs P W L R 0 0 t) (value I ms) (value I ys) := by
  constructor
  · rw [Strip.same_value,Strip.same_value]
    exact rewardSet_mono I ord.steps.sub
  rw [Strip.same_value]
  exact bridge h k.ledger k.path k.span k.reps on k.comparison k.dom k.cut (fun _ a => a)
    k.clock (no_loss h) bl safe alloc k.cut.block tr ord
    (fun _ _ m => pending_at h k.span k.dom k.cut.block covered tr ord done m) k.target k.base items

theorem Terms.plain
    (tr : Blocks (guarded h.hierarchy b.H) (finish I b.H fs).graph (members ls) (members ys))
    (ord : Wood.Order (Charged (guarded h.hierarchy b.H)
      (finish I b.H fs).graph (finish I b.H fs).graph (members ys))
      (members ys) (members (clip I b.H fs ls)) vs)
    (items : b.entries I fs ys vs ⊆ slot.menu) :
    value I (clip I b.H fs ls) ≤ value I ys ∧
    Bridge slot (4*lam) (bill b I fs rows zs P W L R 0 0 t)
      (value I (clip I b.H fs ls)) (value I ys) :=
  k.cross b.x ⟨_,.inl k.path.fixed,rfl⟩ (fun _ r _ => r)
    (fun _ r => h.safe k.path.fixed r.1) k.cut.block
    (guarded_allocation _ b.H (k.ledger.allocation h k.comparison)) tr ord
    (clip_spec h b.H ls).1 items

end
end Joint

end Restricted

end Orienteering.Growth.Completion
