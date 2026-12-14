import Orienteering.SeriesBuild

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

open Discount
variable {ms ns : Moves V} {a h w' : V} {e : V × V} {D₀ D₁ κ : Rat}
  {z₀ : Zone V} {ts ps₀ : List (Trip V)} {j₀ : Group V} {old new : Pairs V}

variable {e₀ : Trip V} {α : Rat} {P : Pairs V → Prop}

variable {bs₀ cs : List (Discount.Block V)} {c₀ : Discount.Block V} {jobs : List (Group V)}
  {sol alt : Group V → List (Trip V)} {walks : Group V → Pairs V} {p₀ : Nat}

variable {amount : Group V → Rat} {other : List (Group V)} {rng : Group V → V}

variable {gs₀ : List (Gap.Slot V)} {x₀ y₀ : V} {devs links : Pairs V} {R₀ ρ : Rat}

variable {d₀ : Layout V} {g₀ : Gap.Slot V}

namespace Loops
open Classical
variable {K U₀ : Pairs V} {φ : Pairs V → Rat} {limit₀ excess₀ : Rat} {z₁ : Trip V} {rings : List (Trip V)}


/-- The analysis chooses one of two states. The menu includes edits
on both states and the loop changes between them. -/
noncomputable def select (I : Instance V) (fs : List (Frame V)) (anchors : List V)
    (τ : Rat) (rings : List (Trip V)) (H : Pairs V) :=
  if τ ≤ saving I fs anchors H then H else H ++ arcs rings

structure Supply (I : Instance V) (A : V → Bool) (fs : List (Frame V)) (anchors : List V)
    (Z : Region V) (a : V) (κ τ δ : Rat) (rings : List (Trip V)) : Prop where
  fixed : A a
  nn : 0 ≤ κ
  loops : ∀ t ∈ rings, Loop I A anchors Z κ t
  enough : 2*τ + 2*δ ≤ saving I fs anchors (arcs rings)

def Affordable (I : Instance V) (A : V → Bool) (fs : List (Frame V)) (anchors : List V)
    (δ : Rat) (H : Pairs V) :=
  Rooted I A anchors H ∧ total (metric I) H - 2*prices fs (unit H anchors) ≤ δ

variable (hist : History I A lam fs s) (stock : Supply I A fs anchors Z a κ τ δ rings)

include hist stock in
theorem Supply.bound (d : Affordable I A fs anchors δ H) :
    τ ≤ saving I fs anchors (select I fs anchors τ rings H) := by
  unfold select
  split
  · assumption
  next bad =>
    have h := (add_cost hist anchors H (arcs rings)).2
    have k := stock.enough
    have p := d.2
    unfold saving at bad
    grind

include hist in
theorem push (p : Rooted I A anchors H) (d : Edit I A κ H H') :
    saving I fs anchors H - κ ≤ saving I fs anchors H' := by
  obtain ⟨x,y,add⟩ := d.global
  have k := add.price hist p.anchored
  have l := d.2
  unfold saving
  grind

def Extended (I : Instance V) (A : V → Bool) (anchors : List V) (Z : Region V)
    (fs : List (Frame V)) (τ : Rat) (P : Pairs V → Prop) (K : Pairs V) :=
  ∃ H, P H ∧ Extension I A anchors Z fs τ H K

theorem base_ok (yes : P H) (enough : τ ≤ saving I fs anchors H) (A : V → Bool) (Z : Region V) :
    Extended I A anchors Z fs τ P H :=
  ⟨H,yes,⟨[],.nil ..,(List.append_nil _).symm⟩,enough⟩

theorem full_ok (yes : P H) (enough : τ ≤ saving I fs anchors (H ++ arcs rings))
    (loop : ∀ z ∈ rings, Loop I A anchors Z κ z) :
    Extended I A anchors Z fs τ P (H ++ arcs rings) :=
  ⟨H,yes,⟨_,complete loop,rfl⟩,enough⟩


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
