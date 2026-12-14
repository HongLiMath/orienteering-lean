import Orienteering.BandRegionsStock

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

variable {oldLoops newLoops : List (Trip V)} {leftZone rightZone : Region V}
    {oldCost newCost : Rat}
variable (c : Data I A b l r η limit t κ α m n p₀ js anchors d₀ β L R walks)

open Discount.Reserve
variable {cfg : Scheme V} {ceiling : Rat} {points : List V} {radius rad : Rat}
  {p' : V → Bool} {res : Rat}

variable {cash goal leftCash rightCash leftGoal rightGoal : Rat}

namespace Regions
variable {areas : List (Region V)}

include c in
theorem select_side (pn : 1 ≤ n) (pos : 0 ≤ lam)
    (u : Cover I A cfg t κ anchors d₀ η limit p₀ areas points ceiling δ)
    (marked : Reserve.Marked d₀.groups walks cfg.base)
    (merged : ∀ j ∈ d₀.groups, ∀ e ∈ walks j,
      (sample I A lam t).rep e.1 = (sample I A lam t).rep e.2)
    (cases : referenceCost I A lam η limit d₀ p₀ walks ≤ cash ∨
      Heavy I A cfg lam anchors d₀ walks points)
    (floor : goal ≤ d₀.width I b.a - movement I d₀ cash) (high : goal ≤ ceiling) :
    ∃ Z ∈ areas, ∃ ts, Side I A cfg lam limit n p₀ anchors d₀ η walks Z κ ceiling δ goal cash ts := by
  rcases cases with low | big
  · obtain ⟨Z,mz⟩ := u.first
    refine ⟨Z,mz,[],.head _,Nat.zero_le _,by simp,?_,.inl ⟨rfl,low⟩⟩
    simpa only [endpoint,arcs,List.flatMap_nil,List.append_nil] using
      Rat.le_trans floor (c.single_saving pos low)
  obtain ⟨Z,mz,⟨ts,m,sz,stock⟩,full⟩ := stocks c pos u marked merged big
  refine ⟨Z,mz,?_⟩
  rw [c.ready.first] at full
  have h := Rat.le_trans high (stock.bound (record I A pos).1 (c.single_direct pos pn))
  unfold select at h
  split at h
  · refine ⟨[],.head _,Nat.zero_le _,by simp,?_,.inr full⟩
    simpa only [endpoint,arcs,List.flatMap_nil,List.append_nil] using h
  exact ⟨ts,m,Nat.le_of_eq sz,stock.loops,h,.inr full⟩
include c in
theorem decide_side (pn : 1 ≤ n) (pos : 0 ≤ lam)
    (u : Cover I A cfg t κ anchors d₀ η limit p₀ areas points ceiling δ)
    (marked : Reserve.Marked d₀.groups walks cfg.base)
    (later : Later (sample I A l t) (sample I A lam t))
    (part : Batch.Contained (d₀.groups.flatMap walks) es)
    (margin : Batch.Margin I d₀.groups walks anchors (2*cfg.g))
    (pay : Ledger I A lam (run I A lam).periods (run I A lam).last rows)
    (high : goalAt I b.a d₀ (funds I cfg anchors points d₀ η limit t p₀ es rows) ≤ ceiling) :
    let cash := funds I cfg anchors points d₀ η limit t p₀ es rows
    ∃ Z ∈ areas, ∃ ts, Side I A cfg lam limit n p₀ anchors d₀ η walks Z κ ceiling δ
      (goalAt I b.a d₀ cash) cash ts := by
  have merged (j) (m : j ∈ d₀.groups) (e) (k : e ∈ walks j) :=
    later (c.ready.merged e (.inr ⟨j,m,(c.comp j m).2 e k⟩))
  apply select_side c pn pos u marked merged _ Rat.le_refl high
  rcases Batch.price_or_pack pos c.pos merged margin (cutoff cfg points) with low | many
  · have h := (record I A pos).1
    have inner := Batch.interior_le h part
    rw [interior_price h pay es] at inner
    left
    unfold referenceCost funds allowanceAt
    grind
  exact .inr many

include c in
theorem select_record (pn : 1 ≤ n) (pos : 0 ≤ lam)
    (u : Cover I A cfg t κ anchors d₀ η limit p₀ areas points (goalAt I b.a d₀ 0) δ)
    (marked : Reserve.Marked d₀.groups walks cfg.base)
    (later : Later (sample I A l t) (sample I A lam t))
    (part : Batch.Contained (d₀.groups.flatMap walks) es)
    (margin : Batch.Margin I d₀.groups walks anchors (2*cfg.g)) (zs : List V) :
    ∃ Z ∈ areas, ∃ v, Selected I A b cfg lam η limit t κ δ n p₀ anchors points zs es d₀ walks Z v := by
  obtain ⟨rows,lg⟩ := (record I A pos).1.ledger
  obtain ⟨p,cut⟩ := listed_exists I A b pos t c.grid.fixed zs
  obtain ⟨Z,mz,ts,side⟩ := decide_side c pn pos u marked later part margin lg
    (ceiling_bound c pos lg es cfg points)
  exact ⟨Z,mz,⟨rows,p,ts⟩,lg,cut,side⟩

end Regions
end Loops
end Series
end Restricted
end Orienteering.Growth.Completion
