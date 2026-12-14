import Orienteering.BandRegionsSelect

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
variable {v₀ v₁ : Choice V}

structure Interval (I : Instance V) (A : V → Bool) (b : Plan V) (cfg : Scheme V)
    (l r η limit t κ α δ β ε : Rat) (m n p₀ : Nat) (js : List Job)
    (anchors points zs : List V) (es : Pairs V) (d : Layout V) (L R : Gap.Slot V → Rat)
    (walks : Group V → Pairs V) (areas : List (Region V)) : Prop where
  data : Data I A b l r η limit t κ α m n p₀ js anchors d β L R walks
  pn : 1 ≤ n
  reserve : directCost I d η limit α p₀ ≤ δ
  cover : Cover I A cfg t κ anchors d η limit p₀ areas points (goalAt I b.a d 0) δ
  area : ∀ Z ∈ areas, Admissible b (sample I A l t) Z
  marked : Reserve.Marked d.groups walks cfg.base
  part : Batch.Contained (d.groups.flatMap walks) es
  margin : Batch.Margin I d.groups walks anchors (2*cfg.g)
  incl : ∀ z, A z = true → z ∈ route b.x b.y zs
  sub : es.Sublist (steps b.x b.y zs)
  control : ∀ rows, Ledger I A l (run I A l).periods (run I A l).last rows →
    ∃ bound, Prune.Path.Control I.d (I.vertices.flatMap rows) b.x b.y zs es bound ∧
      surcharge I.vertices.length cfg d η t α κ bound ≤ ε

def Record (I : Instance V) (A : V → Bool) (b : Plan V) (cfg : Scheme V)
    (lam η limit t κ δ : Rat) (n p₀ : Nat) (anchors points zs : List V) (es : Pairs V)
    (d : Layout V) (walks : Group V → Pairs V) (areas : List (Region V)) (v : Choice V) :=
  ∃ Z ∈ areas, Selected I A b cfg lam η limit t κ δ n p₀ anchors points zs es d walks Z v

theorem small (v : Side I A cfg lam limit n p₀ anchors d₀ η walks Z κ ceiling δ goal cash ts)
    (nn : 0 ≤ κ) (u : Cover I A cfg t κ anchors d₀ η limit p₀ areas points ceiling δ)
    (area : Admissible b s Z) :
    Small I A b s anchors κ d₀ η limit p₀ δ ts := by
  refine ⟨⟨_,area,v.loops⟩,?_⟩
  have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr v.size) nn
  have := u.enough
  grind

variable (ci : Interval I A b cfg l r η limit t κ α δ β ε m n p₀ js anchors points zs es d₀ L R walks areas)
  (a₀ : Record I A b cfg l η limit t κ δ n p₀ anchors points zs es d₀ walks areas v₀)
  (a₁ : Record I A b cfg r η limit t κ δ n p₀ anchors points zs es d₀ walks areas v₁)


include ci in
theorem Interval.select_left :
    ∃ v, Record I A b cfg l η limit t κ δ n p₀ anchors points zs es d₀ walks areas v := by
  obtain ⟨Z,m,v,s⟩ := select_record ci.data ci.pn ci.data.grid.sides.1 ci.cover ci.marked
      (fun ⦃_ _⦄ e => e) ci.part ci.margin zs
  exact ⟨v,Z,m,s⟩

include ci in
theorem Interval.select_right :
    ∃ v, Record I A b cfg r η limit t κ δ n p₀ anchors points zs es d₀ walks areas v := by
  obtain ⟨Z,m,v,s⟩ := select_record ci.data ci.pn ci.data.grid.sides.2.2 ci.cover ci.marked
      (ci.data.grid.samples ci.data.pos) ci.part ci.margin zs
  exact ⟨v,Z,m,s⟩

include ci a₀ a₁ in
theorem Interval.menu :
    DP.Menu (4*l) ε (entry I A b cfg l r η limit m n p₀ d₀ v₀ v₁ zs
      (regular I b cfg anchors points d₀ L R η limit t p₀)) := by
  obtain ⟨U,mu,a₀⟩ := a₀
  obtain ⟨W,mw,a₁⟩ := a₁
  obtain ⟨_,ctrl,room⟩ := ci.control _ a₀.ledger
  exact interval_menu ci.data ci.pn ci.reserve ci.cover.enough (ci.area U mu) (ci.area W mw) ci.incl a₀ a₁ ci.sub ctrl room

include ci a₀ a₁ in
theorem Interval.credit :
    (atChoice I A b r limit n p₀ d₀ v₁).credit =
      atPlan I A b r v₁.cut (endpoint I A r limit n p₀ d₀ v₁.loops) := by
  obtain ⟨U,mu,a₀⟩ := a₀
  obtain ⟨W,mw,a₁⟩ := a₁
  obtain ⟨_,last,_⟩ := passage ci.data ci.pn ci.reserve
    (small a₀.side ci.data.nonneg ci.cover (ci.area U mu)) (small a₁.side ci.data.nonneg ci.cover (ci.area W mw))
  have pair : Two I A b l r η limit t m js anchors zs β (d₀.width I b.a) L R
      v₀.rows v₁.rows v₀.cut v₁.cut :=
    ⟨ci.data.grid,ci.data.pos,ci.incl,a₀.ledger,a₁.ledger,a₀.listed,a₁.listed⟩
  have ready := last.ready
  exact (a₁.listed.price ci.data.grid.sides.2.2 (pair.pair ready).rightRules
    ⟨Mix.Merged.later (ci.data.grid.samples ci.data.pos) ready.merged,ready.paths,ready.suit⟩).credit

include ci a₁ in
theorem Interval.top_credit (eq : r = top limit js) :
    reward I b.x b.y zs ≤ (atChoice I A b r limit n p₀ d₀ v₁).credit := by
  obtain ⟨_,left⟩ := ci.select_left
  rw [ci.credit left a₁]
  obtain ⟨_,_,a₁⟩ := a₁
  subst r
  exact clip_top ci.data.grid.here ci.data.grid.fixed ci.data.grid.diam a₁.ledger a₁.listed.cut _

end Regions
end Loops
end Series
end Restricted
end Orienteering.Growth.Completion
