import Orienteering.SeriesFee
import Orienteering.SeriesDist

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


def toll (I : Instance V) (fs : List (Frame V)) (p₀ : Nat) (j₀ : Group V) :=
  total Discount.Block.weight (Batch.table I fs j₀) / (p₀ : Rat)

def quoteAt (I : Instance V) (fs gs : List (Frame V)) (p₀ : Nat) (η : Rat)
    (walks : Group V → Pairs V) (j₀ : Group V) :=
  objective (metric I) (Batch.table I fs j₀) 1 (walks j₀) + toll I fs p₀ j₀ +
    toll I gs p₀ j₀ + 8*Param.error I.vertices.length η

theorem toll_pos (I : Instance V) (fs : List (Frame V)) (pp : 0 < p₀) (j₀ : Group V) :
    0 ≤ toll I fs p₀ j₀ := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr pp)
  rw [Rat.zero_mul,toll,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr pp))]
  exact total_nonneg _ (fun b _ => b.pos)

def Under (I : Instance V) (fs : List (Frame V)) (j₀ : Group V) (τ : Rat)
    (ts : List (Trip V)) :=
  objective (metric I) (Batch.table I fs j₀) 1 (arcs ts) ≤ τ

theorem under_own (fixed : A x) (pos : 0 ≤ lam) (bound : ∀ v, I.d x v ≤ limit)
    (pp : 0 < p₀) (req : Routes n j₀.qs es) (leg : j₀.zone.Legal es) :
    let fs := (run I A lam).periods
    let sol := Batch.solveGroup I A lam limit n p₀ j₀
    Paired j₀.qs sol ∧ j₀.zone.Legal (arcs sol) ∧ Under I fs j₀
      (objective (metric I) (Batch.table I fs j₀) 1 es + toll I fs p₀ j₀) sol := by
  obtain ⟨p,ok,low,_⟩ := Zone.route_spec I fixed pos bound pp req leg
  refine ⟨p,ok,?_⟩
  unfold Under Batch.table Batch.solveGroup
  rw [p.price (Zone.avoid I j₀.zone _ j₀.qs)]
  exact low

theorem under_both (g : Mix.Grid I A x l r η limit m js) (pp : 0 < p₀)
    (req : Routes n j₀.qs (walks j₀)) (leg : j₀.zone.Legal (walks j₀)) :
    let fs := (run I A l).periods
    let gs := (run I A r).periods
    let k := quoteAt I fs gs p₀ η walks j₀
    let sol := Batch.solveGroup I A l limit n p₀ j₀
    let alt := Batch.solveGroup I A r limit n p₀ j₀
    (Paired j₀.qs sol ∧ j₀.zone.Legal (arcs sol) ∧ Under I fs j₀ k sol) ∧
    (Paired j₀.qs alt ∧ j₀.zone.Legal (arcs alt) ∧ Under I fs j₀ k alt) := by
  have a := under_own g.fixed g.sides.1 g.diam pp req leg
  have b := under_own g.fixed g.sides.2.2 g.diam pp req leg
  refine ⟨⟨a.1,a.2.1,?_⟩,⟨b.1,b.2.1,?_⟩⟩
  · have le := a.2.2
    have := toll_pos I (run I A r).periods pp j₀
    have := error_pos I.vertices.length g.mesh
    unfold Under at le ⊢
    unfold quoteAt
    grind
  have le := b.2.2
  have := toll_pos I (run I A l).periods pp j₀
  have := (zone_dist g j₀ (walks j₀)).2
  have := (zone_dist g j₀ (arcs (Batch.solveGroup I A r limit n p₀ j₀))).1
  unfold Under at le ⊢
  unfold quoteAt
  grind

theorem Between.fee (d : Between I A anchors j₀.zone j₀.qs ts ps₀ α H)
    (h : History I A lam fs s) (u : Under I fs j₀ τ ts) (v : Under I fs j₀ τ ps₀)
    (sub : H ⊆ H') :
    total (metric I) H ≤ τ + earned (Batch.table I fs j₀) H' + α := by
  have low := objective_le I (Batch.table I fs j₀) sub
  have pos : ∀ e, 0 ≤ Discount.residual (metric I) (Batch.table I fs j₀) e :=
    Zone.positive h j₀.zone j₀.qs
  unfold Under at u v
  rcases d.price with a | a <;> have := a.fee pos <;> grind


end Series

end Restricted

end Orienteering.Growth.Completion
