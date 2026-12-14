import Orienteering.SeriesResult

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


/-- The surcharge only involves prices of blocks meeting the path
without containing it. This is a single valid test of the grid. -/
noncomputable def splitBy (X : Region V) (D : Region V) : Rat :=
  if hits X D ∧ ¬Prune.Sub X D then 1 else 0

omit [DecidableEq V] in
theorem split_weights (X : Region V) : Weights (splitBy X) := by
  constructor
  · exact if_neg (fun h => h.2 (fun ⦃_⦄ _ => trivial))
  intro D
  unfold splitBy
  split <;> grind

omit [DecidableEq V] in
theorem split_total (X : Region V) (hx : X x) (ds : List (Atom V)) :
    total (fun a => splitBy X a.cell * a.price) ds =
      total (Prune.paid X) ds - total (Prune.Path.common X) ds := by
  induction ds with
  | nil => simp only [total]; grind
  | cons d ds ih =>
    have add : Prune.Sub X d.cell → hits X d.cell := fun m => ⟨x,hx,m hx⟩
    simp only [total,ih]
    unfold splitBy Prune.paid Prune.Path.common
    split <;> split <;> split <;> grind

theorem base_test (l : Ledger I A lam fs s rows)
    (b : Plan V) (zs : List V) (L R : Gap.Slot V → Rat) :
    baseCost b I fs rows zs L R =
      4*prices fs (splitBy (vertices b.x b.y zs)) - 2*length I b.x b.y zs +
        total L b.gaps + total R b.gaps := by
  have eq := Prune.Path.comparison I.d (I.vertices.flatMap rows) b.x b.y zs
  have first : vertices b.x b.y zs b.x := List.mem_cons_self
  have k : total (separation b.x b.y) (I.vertices.flatMap rows) = prices fs (across b.x b.y) :=
    l.measure (across b.x b.y)
  rw [steps_length,k] at eq
  unfold baseCost
  rw [← l.measure (splitBy _),split_total _ first]
  grind

theorem adjusted_change (g : Mix.Grid I A x l r η limit m js)
    (lo : Ledger I A l (run I A l).periods (run I A l).last us)
    (hi : Ledger I A r (run I A r).periods (run I A r).last ws)
    (diff : Param.Dist leftCash rightCash (4*Param.error I.vertices.length η))
    (b : Plan V) (d : Layout V) (zs : List V) (L R : Gap.Slot V → Rat) :
    adjusted I b d (run I A r).periods ws zs L R rightCash ≤
      adjusted I b d (run I A l).periods us zs L R leftCash + 16*Param.error I.vertices.length η := by
  have k := (endpoint_prices g.here g.pair g.fixed g.mesh
    (fun y => Rat.le_trans (g.diam y) g.cover) (split_weights (vertices b.x b.y zs))).2
  have h := (gap_change I d diff).2
  unfold adjusted
  rw [base_test lo,base_test hi]
  grind

end Loops

end Series

end Restricted

end Orienteering.Growth.Completion
