import Orienteering.SeriesPolynomial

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


noncomputable def crossings (H : Pairs V) (D : Region V) : Rat :=
  let n := Discount.load (testBlock D) H
  if n ≤ 2 then n * (1/2) else 1

omit [DecidableEq V] in
theorem crossing_weights (H : Pairs V) : Weights (crossings H) := by
  constructor
  · have nil : Discount.load (testBlock full) H = 0 := by
      refine Eq.trans ?_ (Prune.sum_zero H)
      apply congr_total
      intro e _
      simp [crosses,testBlock,full]
    simp only [crossings,nil]
    split <;> grind
  intro D
  have pos : 0 ≤ Discount.load (testBlock D) H :=
    total_nonneg H (fun e _ => by unfold crosses; split <;> grind)
  unfold crossings
  dsimp only
  have eq : 2*(Discount.load (testBlock D) H * (1/2)) = Discount.load (testBlock D) H := by grind
  split <;> grind

theorem all_price (h : History I A lam fs s) (H : Pairs V) :
    objective (metric I) (increments fs) 1 H = total (metric I) H - 2*prices fs (crossings H) := by
  rw [objective,← price_table h,← total_scale]
  apply congrArg
  apply congr_total
  intro b _
  have same : Discount.load (testBlock (accepts b.mask)) H = Discount.load b H := by
    apply congr_total
    intro e _
    simp only [crosses,mask_ok]
  simp only [crossings,same,Rat.mul_one]
  split <;> grind

theorem funds_dist (g : Mix.Grid I A x l r η limit m js)
    (lo : Ledger I A l (run I A l).periods (run I A l).last us)
    (hi : Ledger I A r (run I A r).periods (run I A r).last ws)
    (cfg : Scheme V) (anchors points : List V) (d : Layout V) (t : Rat) (p₀ : Nat) (es : Pairs V) :
    Param.Dist (funds I cfg anchors points d η limit t p₀ es us)
      (funds I cfg anchors points d η limit t p₀ es ws) (4*Param.error I.vertices.length η) := by
  have h := endpoint_prices g.here g.pair g.fixed g.mesh
    (fun y => Rat.le_trans (g.diam y) g.cover) (crossing_weights es)
  have low := (record I A g.sides.1).1
  have high := (record I A g.sides.2.2).1
  unfold funds
  rw [← interior_price low lo,← interior_price high hi,all_price low,all_price high]
  unfold Param.Dist at *
  grind

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
