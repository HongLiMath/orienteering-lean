import Orienteering.ReturnQuota
import Orienteering.VirtualSplice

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


/-- A list of offered changes can be read in either direction.
It can contain extra changes that are never used. -/
abbrev Moves (V : Type) := List (Pairs V × Pairs V)

inductive Through {V : Type} (P : Pairs V → Pairs V → Prop) (ms : Moves V) :
    Pairs V → Pairs V → Prop where
  | stay (h) : Through P ms h h
  | step {h k} : (h,k) ∈ ms → P h k → Through P ms h k
  | rev {h k} : Through P ms h k → Through P ms k h
  | trans {h k w} : Through P ms h k → Through P ms k w → Through P ms h w

variable {ms ns : Moves V} {P Q : Pairs V → Pairs V → Prop}

omit [DecidableEq V] in
theorem Through.map (d : Through P ms H H') (f : Pairs V → Pairs V)
    (sub : ∀ h k, (h,k) ∈ ms → P h k → (f h,f k) ∈ ns ∧ Q (f h) (f k)) :
    Through Q ns (f H) (f H') := by
  induction d with
  | stay => exact .stay _
  | step m h => exact .step (sub _ _ m h).1 (sub _ _ m h).2
  | rev _ a => exact .rev a
  | trans _ _ a b => exact .trans a b

omit [DecidableEq V] in
theorem Through.mono (d : Through P ms H H') (sub : ms ⊆ ns) :
    Through P ns H H' := d.map id (fun _ _ m h => ⟨sub m,h⟩)

omit [DecidableEq V] in
theorem Through.append (d : Through P ms H H') (e : Through P ns H' ds) :
    Through P (ms ++ ns) H ds :=
  .trans (d.mono (fun _ m => List.mem_append.mpr (.inl m))) (e.mono (fun _ m => List.mem_append.mpr (.inr m)))

variable {ms : Moves V}

/-- Each pair is ordered as an insertion. Both directions of the
reward crossing are covered by the very same list. -/
def offers (I : Instance V) (A : V → Bool) (b : Plan V) (l : Rat) (ms : Moves V) :=
  let f := run I A l
  ms.flatMap fun e => candidatesFor I (reroute b e.1) e.2 f.periods f.last

def menu (I : Instance V) (A : V → Bool) (b : Plan V) (l r η : Rat) (m : Nat)
    (ms : Moves V) (last : Pairs V) :=
  offers I A b l ms ++ table I A (reroute b last) l r η m

theorem menu_size (I : Instance V) (A : V → Bool) (b : Plan V) (lo : 0 ≤ l)
    (order : l ≤ r) (η : Rat) (m : Nat) (ms : Moves V) (last : Pairs V) :
    (menu I A b l r η m ms last).length ≤ ms.length*cap I.vertices.length +
      tableBound I.vertices.length last.length m ∧
    ∀ e ∈ menu I A b l r η m ms last, e.credit ≤ value I (e.emit ++ [b.y]) := by
  have h := (record I A lo).1
  have rep := table_size I A (reroute b last) lo order η m
  constructor
  · rw [menu,List.length_append]
    exact Nat.add_le_add (flat_bound (fun _ _ => (candidates_size h _ _).1)) rep.1
  intro e me
  rcases List.mem_append.mp me with left | right
  · obtain ⟨v,_,mv⟩ := List.mem_flatMap.mp left
    exact (candidates_size h (reroute b v.1) v.2).2 _ mv
  exact rep.2 e right

structure Ready (I : Instance V) (A : V → Bool) (b : Plan V) (q : State V)
    (anchors : List V) (β W : Rat) (L R : Discount.Gap.Slot V → Rat) (H : Pairs V) : Prop where
  merged : Merged q H
  paths : Anchored I A H anchors
  suit : Suitable I A (reroute b H) β W L R

structure Paid (I : Instance V) (A : V → Bool) (b : Plan V) (l t : Rat) (us : V → List (Atom V))
    (anchors zs : List V) (β W : Rat) (L R : Discount.Gap.Slot V → Rat)
    (τ : Rat) (H H' : Pairs V) : Prop where
  old : Ready I A b (sample I A l t) anchors β W L R H
  new : Ready I A b (sample I A l t) anchors β W L R H'
  add : ∃ x y, Insert I A H H' x y
  cost : ∃ δ : Rat, 0 ≤ δ ∧ total (Discount.metric I) H' ≤ total (Discount.metric I) H + δ ∧
    Restricted.bill (reroute b H) I (run I A l).periods us zs anchors W L R 0 0 t + δ ≤ τ


end Series

end Restricted

end Orienteering.Growth.Completion
