import Orienteering.SeriesInterval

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

variable {v₀ v₁ : Choice V}

variable (ci : Interval I A b cfg l r η limit t κ α δ β ε m n p₀ js anchors points zs es d₀ L R walks Z)
  (a₀ : Selected I A b cfg l η limit t κ δ n p₀ anchors points zs es d₀ walks Z v₀)
  (a₁ : Selected I A b cfg r η limit t κ δ n p₀ anchors points zs es d₀ walks Z v₁)


include ci in
theorem Interval.select_left :
    ∃ v, Selected I A b cfg l η limit t κ δ n p₀ anchors points zs es d₀ walks Z v :=
  select_record ci.data ci.pn ci.data.grid.sides.1 ci.cover ci.marked
    (fun ⦃_ _⦄ e => e) ci.part ci.margin zs

include ci in
theorem Interval.select_right :
    ∃ v, Selected I A b cfg r η limit t κ δ n p₀ anchors points zs es d₀ walks Z v :=
  select_record ci.data ci.pn ci.data.grid.sides.2.2 ci.cover ci.marked
    (ci.data.grid.samples ci.data.pos) ci.part ci.margin zs

include ci a₀ a₁ in
theorem Interval.menu :
    DP.Menu (4*l) ε (entry I A b cfg l r η limit m n p₀ d₀ v₀ v₁ zs
      (regular I b cfg anchors points d₀ L R η limit t p₀)) := by
  obtain ⟨_,ctrl,room⟩ := ci.control _ a₀.ledger
  exact interval_menu ci.data ci.pn ci.reserve ci.cover ci.area ci.incl a₀ a₁ ci.sub ctrl room

include ci a₀ a₁ in
theorem Interval.credit :
    (atChoice I A b r limit n p₀ d₀ v₁).credit =
      atPlan I A b r v₁.cut (endpoint I A r limit n p₀ d₀ v₁.loops) := by
  obtain ⟨_,last,_⟩ := passage ci.data ci.pn ci.reserve
    (a₀.side.small ci.data.nonneg ci.cover ci.area) (a₁.side.small ci.data.nonneg ci.cover ci.area)
  have pair : Two I A b l r η limit t m js anchors zs β (d₀.width I b.a) L R
      v₀.rows v₁.rows v₀.cut v₁.cut :=
    ⟨ci.data.grid,ci.data.pos,ci.incl,a₀.ledger,a₁.ledger,a₀.listed,a₁.listed⟩
  have ready := last.ready
  exact (a₁.listed.price ci.data.grid.sides.2.2 (pair.pair ready).rightRules
    ⟨Mix.Merged.later (ci.data.grid.samples ci.data.pos) ready.merged,ready.paths,ready.suit⟩).credit

theorem clip_top (here : job I A ∈ js) (fixed : A b.x)
    (diam : ∀ z, I.d b.x z ≤ limit)
    (lg : Ledger I A (top limit js) (run I A (top limit js)).periods
      (run I A (top limit js)).last rows)
    (cut : minimalAt I A b (top limit js) t zs xs) (H : Pairs V) :
    reward I b.x b.y zs ≤ ordinaryAt I A (reroute b H) (top limit js) xs := by
  have hist := (record I A (top_nonnegative limit js)).1
  let fs := (run I A (top limit js)).periods
  have inc (v : V) (mem : v ∈ route b.x b.y zs) (pos : 0 < I.w v) : v ∈ clip I H fs xs := by
    by_cases m : v ∈ clip I H fs xs
    · exact m
    obtain ⟨D,rule,inside,_⟩ := (clip_spec hist H xs).1.cover (x := v) (cut.sub (.inl mem)) m
    have low := lg.rule_full rule.1 v inside
    have up := lg.row_time hist v
    have deadline := hist.deadline fixed diam
    have upper : Growth.upper I limit ≤ top limit js := top_bound limit here
    have mul := Rat.mul_le_mul_of_nonneg_right upper (I.positive v)
    have high := upper_high I limit v pos
    grind
  change value I (route b.x b.y zs) ≤ value I (clip I H fs xs)
  rw [Strip.same_value,Strip.same_value]
  apply Prune.Path.compare_sum
  intro z _
  have := I.positive z
  by_cases mz : z ∈ route b.x b.y zs
  · by_cases pos : 0 < I.w z
    · simp only [if_pos mz,if_pos (inc z mz pos)]
      exact Rat.le_refl
    split <;> split <;> grind
  split <;> split <;> grind

include ci a₁ in
theorem Interval.top_credit (eq : r = top limit js) :
    reward I b.x b.y zs ≤ (atChoice I A b r limit n p₀ d₀ v₁).credit := by
  obtain ⟨_,left⟩ := ci.select_left
  rw [ci.credit left a₁]
  subst r
  exact clip_top ci.data.grid.here ci.data.grid.fixed ci.data.grid.diam a₁.ledger a₁.listed.cut _

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
