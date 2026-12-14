import Orienteering.SeriesConnect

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


open Classical
noncomputable section

/-- Eligibility and the truncated number of crossings only depend
on the mask. The zero-weight block below is a way to evaluate both
tests on a set, before a growth record has been selected. -/
def testBlock (D : Region V) : Discount.Block V :=
  ⟨fun v => decide (D v),0,Rat.le_refl⟩

def fraction (I : Instance V) (j₀ : Group V) (H : Pairs V) (D : Region V) : Rat :=
  let c := testBlock D
  let n := Discount.load c H
  if Batch.acceptsPrice I j₀ c then (if n ≤ 2 then n * (1/2) else 1) else 0

omit [DecidableEq V] in
theorem fraction_ok (I : Instance V) (j₀ : Group V) (H : Pairs V) :
    Weights (fraction I j₀ H) := by
  constructor
  · have nil : Discount.load (testBlock full) H = 0 := by
      refine Eq.trans ?_ (Prune.sum_zero H)
      apply congr_total
      intro e _
      simp [crosses,testBlock,full]
    simp only [fraction,nil]
    split <;> grind
  intro D
  have pos : 0 ≤ Discount.load (testBlock D) H :=
    total_nonneg H (fun e _ => by unfold crosses; split <;> grind)
  unfold fraction
  dsimp only
  have eq : 2*(Discount.load (testBlock D) H * (1/2)) = Discount.load (testBlock D) H := by grind
  split <;> (try split) <;> grind

omit [DecidableEq V] in
theorem mask_ok (b : Discount.Block V) :
    (testBlock (accepts b.mask)).mask = b.mask := by
  funext v
  simp [testBlock,accepts]

omit [DecidableEq V] in
theorem as_price (I : Instance V) (j₀ : Group V) (H : Pairs V) (b : Discount.Block V) :
    (if Batch.acceptsPrice I j₀ b then
      b.weight * (if Discount.load b H ≤ 2*1 then Discount.load b H else 2*1) else 0) =
    2 * (fraction I j₀ H (accepts b.mask) * b.weight) := by
  have eq : Batch.acceptsPrice I j₀ (testBlock (accepts b.mask)) = Batch.acceptsPrice I j₀ b := by
    simp only [Batch.acceptsPrice,Zone.acceptsBlock,Discount.free,mask_ok]
  have same : Discount.load (testBlock (accepts b.mask)) H = Discount.load b H := by
    apply congr_total
    intro e _
    simp only [crosses,mask_ok]
  simp only [fraction,eq,same,Rat.mul_one]
  split <;> (try split) <;> grind

theorem zone_price (h : History I A lam fs s) (j₀ : Group V) (H : Pairs V) :
    objective (metric I) (Batch.table I fs j₀) 1 H =
      total (metric I) H - 2 * prices fs (fraction I j₀ H) := by
  rw [objective,Batch.table_eq,Batch.sum_filter,← price_table h,← total_scale]
  apply congrArg
  exact congr_total _ (fun c _ => as_price I j₀ H c)

theorem zone_dist (g : Mix.Grid I A x l r η limit m js) (j₀ : Group V) (H : Pairs V) :
    Param.Dist (objective (metric I) (Batch.table I (run I A l).periods j₀) 1 H)
      (objective (metric I) (Batch.table I (run I A r).periods j₀) 1 H)
      (4*Param.error I.vertices.length η) := by
  obtain ⟨lo,_,hi⟩ := g.sides
  have h := endpoint_prices g.here g.pair g.fixed g.mesh (fun y => Rat.le_trans (g.diam y) g.cover) (fraction_ok I j₀ H)
  rw [zone_price (record I A lo).1,zone_price (record I A hi).1]
  unfold Param.Dist at *
  grind

end

end Series

end Restricted

end Orienteering.Growth.Completion
