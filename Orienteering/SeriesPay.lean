import Orienteering.SeriesBill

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

variable {cash : Rat}


structure Account (I : Instance V) (A : V → Bool) (b : Plan V) (l r η limit t κ : Rat)
    (m : Nat) (js : List Job) (anchors : List V) (d : Layout V)
    (β : Rat) (L R : Gap.Slot V → Rat) (amount : Group V → Rat) (cash : Rat) : Prop where
  grid : Mix.Grid I A b.x l r η limit m js
  nonneg : 0 ≤ κ
  ready : Prepared I A b (sample I A l t) d β L R
  sep : Batch.Disjoint d.groups
  skip : ∀ j ∈ d.groups, ∀ v ∈ anchors, ¬ j.zone.vet v
  enough : total amount d.groups ≤ cash

variable (c : Account I A b l r η limit t κ m js anchors d₀ β L R amount cash)

theorem greatest_le {a b c u : Rat} (f : a ≤ u) (g : b ≤ u) (h : c ≤ u) :
    greatest a b c ≤ u := by
  unfold greatest; split <;> split <;> assumption

include c in
theorem Account.change (d : Both I A κ
    (Placed I A anchors b.a (run I A l).periods amount α d₀) H H')
    (us ws : V → List (Atom V)) (zs : List V) (k : Nat) :
    Paid I A b l t us anchors zs β (d₀.width I b.a) L R
      (estimate b I A l r η t us ws zs L R d₀ cash α κ k) H H' := by
  refine ⟨d.2.1.ready c.ready,d.2.2.ready c.ready,d.1.global,κ,c.nonneg,d.1.2,?_⟩
  have u := d.2.1.movement (record I A c.grid.sides.1).1 c.sep c.skip c.enough
  have v := (balance_le b I A l r us ws zs L R).1
  have w := (extra_le I.vertices.length (k+6*I.vertices.length+1) η t α κ c.grid.mesh).1
  unfold baseCost at v
  simp only [estimate,Restricted.bill,Plan.change,reroute]
  grind

include c in
theorem Account.fixed (d : Placed I A anchors b.a (run I A l).periods amount 0 d₀ H)
    (us ws : V → List (Atom V)) (zs : List V) (α : Rat) :
    Return.budget I A (reroute b H) l r η t us ws anchors zs (d₀.width I b.a) L R ≤
      estimate b I A l r η t us ws zs L R d₀ cash α κ H.length := by
  have u := d.movement (record I A c.grid.sides.1).1 c.sep c.skip c.enough
  have shift := d.paths.change c.grid
  obtain ⟨v,v'⟩ := balance_le b I A l r us ws zs L R
  obtain ⟨_,w,k,p⟩ := extra_le I.vertices.length (H.length+6*I.vertices.length+1) η t α κ c.grid.mesh
  unfold baseCost at v v'
  unfold edgeError at k p
  unfold estimate Return.budget
  apply greatest_le
  · simp only [sideBill,Restricted.bill,Plan.change,reroute]
    grind
  · simp only [Mix.budget,Plan.change,reroute]
    grind
  simp only [sideBill,Restricted.bill,Plan.change,reroute]
  grind


end Series

end Restricted

end Orienteering.Growth.Completion
