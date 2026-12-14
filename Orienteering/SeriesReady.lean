import Orienteering.SeriesSteps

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


def Layout.possible (d : Layout V) (e : V × V) :=
  e ∈ d.transitions ∨ ∃ j ∈ d.groups, j.zone.inside e

/-- All geometric tests involving the prescribed paths are made
on the sets, not on the output of a particular flow computation. -/
structure Prepared (I : Instance V) (A : V → Bool) (b : Plan V) (q : State V)
    (d : Layout V) (β : Rat) (L R : Gap.Slot V → Rat) : Prop where
  first : b.x = d.start
  last : b.y = d.last
  gaps : b.gaps = d.gaps
  fixed : A b.x
  pins : ∀ g ∈ b.gaps, A g.l ∧ A g.r
  expand : ∀ e, Gap.Realizable I b.allowed b.n e
  geo : ∃ p : V → Rat,
    (∀ ds, (∀ e ∈ ds, b.allowed e) → Gap.Geometry I [] ds p β L R b.gaps) ∧
    d.progress p + (I.d b.a b.y - I.d b.a b.x) - (p b.y - p b.x) ≤ d.width I b.a
  outside : ∀ g ∈ b.gaps, ∀ e, d.possible e → ¬ Gap.usable g e
  merged : ∀ e, d.possible e → q.rep e.1 = q.rep e.2

theorem Placed.possible (d : Placed I A anchors a fs amount α d₀ H)
    (m : e ∈ H) : d₀.possible e := by
  obtain ⟨K,p,eq⟩ := d.panel
  exact (List.mem_append.mp (eq.mem_iff.mp m)).elim (fun k => .inr (p.legal _ k)) Or.inl

theorem Placed.ready (d : Placed I A anchors b.a fs amount α d₀ H)
    (w : Prepared I A b q d₀ β L R) :
    Ready I A b q anchors β (d₀.width I b.a) L R H := by
  obtain ⟨p,geo,le⟩ := w.geo
  refine ⟨fun _ m => w.merged _ (d.possible m),d.paths.anchored,w.fixed,w.pins,w.expand,
    p,d₀.progress p,L,R,?_,?_,?_⟩
  · change Gap.Pattern p b.x b.y b.gaps H _
    rw [w.first,w.last,w.gaps]
    exact d.layout p
  · intro ds sub
    have g := geo ds sub
    exact ⟨g.pos,g.lip,g.order,g.low,g.high,
      fun _ m _ u => w.outside _ m _ (d.possible u),g.between⟩
  change d₀.progress p + total L b.gaps + total R b.gaps + (I.d b.a b.y - I.d b.a b.x) -
    (p b.y - p b.x) ≤ d₀.width I b.a + total L b.gaps + total R b.gaps
  grind

/-- Charge the full length of the transitions. The lower bound on
the length of the paths pays for the prescribed displacement and
half the total distance of the reversed deviations. -/
theorem Placed.saving (d : Placed I A anchors a fs amount α d₀ H)
    (h : History I A lam fs s) (sep : Batch.Disjoint d₀.groups)
    (skip : ∀ j ∈ d₀.groups, ∀ v ∈ anchors, ¬ j.zone.vet v) :
    2*(total (metric I) H + d₀.width I a - 4*prices fs (unit H anchors)) + d₀.gain I ≤
      4*(total amount d₀.groups + α + total (metric I) d₀.transitions) := by
  obtain ⟨K,p,eq⟩ := d.panel
  have u := p.bound (H' := H) h sep skip
    (fun _ m => eq.mem_iff.mpr (List.mem_append.mpr (.inl m)))
  have v := perm_total eq (metric I)
  rw [total_append] at v
  have := d.long
  grind


end Series

end Restricted

end Orienteering.Growth.Completion
