import Orienteering.SeriesExtra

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


noncomputable def cost (b : Plan V) (I : Instance V) (A : V → Bool) (l r η t : Rat)
    (us ws : V → List (Atom V)) (zs : List V) (L R : Gap.Slot V → Rat)
    (W τ κ : Rat) (h : Nat) :=
  balance b I A l r us ws zs L R + W - τ +
    extra I.vertices.length (h+6*I.vertices.length+1) η t κ κ

structure Backup (I : Instance V) (A : V → Bool) (b : Plan V) (l r η limit t : Rat)
    (m : Nat) (js : List Job) (anchors : List V) (β W : Rat) (L R : Gap.Slot V → Rat)
    (a : V) (Z : Region V) (κ τ δ : Rat) (rings : List (Trip V)) (P : Pairs V → Prop) : Prop where
  grid : Mix.Grid I A b.x l r η limit m js
  pos : 0 ≤ t
  stock : Supply I A (run I A l).periods anchors Z a κ τ δ rings
  area : Admissible b (sample I A l t) Z
  ready : ∀ H, P H → Ready I A b (sample I A l t) anchors β W L R H
  low : ∀ H, P H → Affordable I A (run I A l).periods anchors δ H

variable (bk : Backup I A b l r η limit t m js anchors β W L R a Z κ τ δ rings P)

include bk in
theorem Backup.more (u : Extended I A anchors Z (run I A l).periods α P H) :
    Ready I A b (sample I A l t) anchors β W L R H := by
  obtain ⟨_,m,⟨_,z,rfl⟩,_⟩ := u
  exact z.ready bk.area (bk.ready _ m)

include bk in
theorem Backup.change (u : Both I A κ
    (Extended I A anchors Z (run I A l).periods (τ-κ-κ) P) H H')
    (us ws : V → List (Atom V)) (zs : List V) (k : Nat) :
    Paid I A b l t us anchors zs β W L R (cost b I A l r η t us ws zs L R W τ κ k) H H' := by
  refine ⟨bk.more u.2.1,bk.more u.2.2,u.1.global,κ,bk.stock.nn,u.1.2,?_⟩
  obtain ⟨_,_,_,enough⟩ := u.2.1
  have v := (balance_le b I A l r us ws zs L R).1
  have w := (extra_le I.vertices.length (k+6*I.vertices.length+1) η t κ κ bk.grid.mesh).1
  unfold baseCost at v
  unfold saving at enough
  simp only [cost,Restricted.bill,Plan.change,reroute]
  grind

include bk in
theorem Backup.fixed (p : P H) (u : τ ≤ saving I (run I A l).periods anchors H)
    (us ws : V → List (Atom V)) (zs : List V) :
    Return.budget I A (reroute b H) l r η t us ws anchors zs W L R ≤
      cost b I A l r η t us ws zs L R W τ κ H.length := by
  have shift := (bk.low H p).1.change bk.grid
  obtain ⟨v,v'⟩ := balance_le b I A l r us ws zs L R
  obtain ⟨_,w,k,p⟩ := extra_le I.vertices.length (H.length+6*I.vertices.length+1) η t κ κ bk.grid.mesh
  unfold baseCost at v v'
  unfold edgeError at k p
  unfold saving at u
  unfold cost Return.budget
  apply greatest_le
  · simp only [sideBill,Restricted.bill,Plan.change,reroute]
    grind
  · simp only [Mix.budget,Plan.change,reroute]
    grind
  simp only [sideBill,Restricted.bill,Plan.change,reroute]
  grind


end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
