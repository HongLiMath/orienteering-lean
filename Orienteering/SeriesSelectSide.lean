import Orienteering.SeriesCombined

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


noncomputable def funds (I : Instance V) (cfg : Scheme V) (anchors points : List V) (d : Layout V)
    (η limit t : Rat) (p₀ : Nat) (es : Pairs V) (rows : V → List (Atom V)) :=
  Prune.Path.inside I.d (I.vertices.flatMap rows) es +
    allowanceAt I d anchors (cutoff cfg points) p₀ η limit t

def goalAt (I : Instance V) (a : V) (d : Layout V) (cash : Rat) :=
  d.width I a - movement I d cash

include c in
theorem decide_side (pn : 1 ≤ n) (pos : 0 ≤ lam)
    (u : Cover I A cfg t κ anchors d₀ η limit p₀ Z points ceiling δ)
    (marked : Reserve.Marked d₀.groups walks cfg.base)
    (later : Later (sample I A l t) (sample I A lam t))
    (part : Batch.Contained (d₀.groups.flatMap walks) es)
    (margin : Batch.Margin I d₀.groups walks anchors (2*cfg.g))
    (pay : Ledger I A lam (run I A lam).periods (run I A lam).last rows)
    (high : goalAt I b.a d₀ (funds I cfg anchors points d₀ η limit t p₀ es rows) ≤ ceiling) :
    let cash := funds I cfg anchors points d₀ η limit t p₀ es rows
    ∃ ts, Side I A cfg lam limit n p₀ anchors d₀ η walks Z κ ceiling δ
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

theorem Supply.lower (h : Supply I A fs anchors Z a κ ceiling δ rings) (le : τ ≤ ceiling) :
    Supply I A fs anchors Z a κ τ δ rings :=
  ⟨h.fixed,h.nn,h.loops,by have := h.enough; grind⟩

theorem alternatives
    (g : Mix.Grid I A x l r η limit m js)
    (v : Side I A cfg l limit n p₀ anchors d₀ η walks Z κ ceiling δ leftGoal leftCash oldLoops)
    (w : Side I A cfg r limit n p₀ anchors d₀ η walks Z κ ceiling δ rightGoal rightCash newLoops)
    (le : τ + 4*Param.error I.vertices.length η ≤ ceiling) :
    (oldLoops = [] ∧ newLoops = [] ∧ referenceCost I A l η limit d₀ p₀ walks ≤ leftCash) ∨
    ∃ ts ∈ bank I A cfg l r, Supply I A (run I A l).periods anchors Z d₀.start κ τ δ ts := by
  have fromR (h : ∃ rs ∈ catalogAt I A r cfg.g cfg.base cfg.large,
      Supply I A (run I A r).periods anchors Z d₀.start κ ceiling δ rs) :
      ∃ ts ∈ bank I A cfg l r, Supply I A (run I A l).periods anchors Z d₀.start κ τ δ ts := by
    obtain ⟨rs,m,p⟩ := h
    exact ⟨rs,List.mem_append.mpr (.inr m),from_right g (p.lower le)⟩
  rcases v.caseOf with ⟨eq,k⟩ | ⟨rs,m,p⟩
  · rcases w.caseOf with ⟨eq',_⟩ | r
    · exact .inl ⟨eq,eq',k⟩
    exact .inr (fromR r)
  have := error_pos I.vertices.length g.mesh
  exact .inr ⟨_,List.mem_append.mpr (.inl m),p.lower (by grind)⟩

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
