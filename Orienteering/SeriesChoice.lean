import Orienteering.SeriesRequired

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


include c in
theorem ceiling_bound (pos : 0 ≤ lam)
    (pay : Ledger I A lam (run I A lam).periods (run I A lam).last rows)
    (es : Pairs V) (cfg : Scheme V) (points : List V) :
    goalAt I b.a d₀ (funds I cfg anchors points d₀ η limit t p₀ es rows) ≤ goalAt I b.a d₀ 0 := by
  have h := (record I A pos).1
  have nn : 0 ≤ objective (metric I) (increments (run I A lam).periods) 1 es := by
    rw [← due_eq,due]
    apply Rat.add_nonneg
    · apply total_nonneg
      rintro ⟨u,v⟩ _
      unfold Discount.residual metric
      rw [incremental_price h]
      have := h.feasible u v
      dsimp only; grind
    exact total_nonneg _ (fun _ _ => penalty_nonneg ..)
  rw [interior_price h pay] at nn
  have tol := Rat.le_trans (total_nonneg _ (fun j _ => toll_pos I (run I A lam).periods c.pp j))
    (c.tolls pos)
  have := Rat.mul_nonneg (show (0:Rat) ≤ ((anchors.length + cutoff cfg points : Nat):Rat)
    from Rat.natCast_nonneg) c.pos
  unfold goalAt movement funds allowanceAt
  grind

/-- A witness for a single record. None of its fields are inputs
of the candidate enumeration. -/
structure Choice (V : Type) where
  rows : V → List (Atom V)
  cut : V → Bool
  loops : List (Trip V)

structure Selected (I : Instance V) (A : V → Bool) (b : Plan V) (cfg : Scheme V)
    (lam η limit t κ δ : Rat) (n p₀ : Nat) (anchors points zs : List V) (es : Pairs V)
    (d : Layout V) (walks : Group V → Pairs V) (Z : Region V) (v : Choice V) : Prop where
  ledger : Ledger I A lam (run I A lam).periods (run I A lam).last v.rows
  listed : Listed I A b lam t zs v.cut
  side : let cash := funds I cfg anchors points d η limit t p₀ es v.rows
         Side I A cfg lam limit n p₀ anchors d η walks Z κ (goalAt I b.a d 0) δ
           (goalAt I b.a d cash) cash v.loops

include c in
theorem select_record (pn : 1 ≤ n) (pos : 0 ≤ lam)
    (u : Cover I A cfg t κ anchors d₀ η limit p₀ Z points (goalAt I b.a d₀ 0) δ)
    (marked : Reserve.Marked d₀.groups walks cfg.base)
    (later : Later (sample I A l t) (sample I A lam t))
    (part : Batch.Contained (d₀.groups.flatMap walks) es)
    (margin : Batch.Margin I d₀.groups walks anchors (2*cfg.g)) (zs : List V) :
    ∃ v, Selected I A b cfg lam η limit t κ δ n p₀ anchors points zs es d₀ walks Z v := by
  obtain ⟨rows,lg⟩ := (record I A pos).1.ledger
  obtain ⟨p,cut⟩ := listed_exists I A b pos t c.grid.fixed zs
  obtain ⟨ts,side⟩ := decide_side c pn pos u marked later part margin lg
    (ceiling_bound c pos lg es cfg points)
  exact ⟨⟨rows,p,ts⟩,lg,cut,side⟩

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
