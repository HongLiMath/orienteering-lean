import Orienteering.SeriesFlow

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


/-- Once eligibility has been tested, a path in a different
group can increase the total refund, but cannot use it a second time. -/
theorem collect (h : History I A lam fs s) (sep : Batch.Disjoint jobs)
    (skip : ∀ j ∈ jobs, ∀ v ∈ anchors, ¬ j.zone.vet v) (H : Pairs V) :
    total (fun j => earned (Batch.table I fs j) H) jobs ≤ 2 * prices fs (unit H anchors) := by
  unfold earned
  rw [Batch.batch_sum I fs jobs (fun _ b => if Discount.touches b H then 2*b.weight else 0),
    ← price_table h,← total_scale]
  apply Prune.Path.compare_sum
  intro b m
  have pos : 0 ≤ 2*(unit H anchors (accepts b.mask)*b.weight) := by
    apply Rat.mul_nonneg (by decide)
    apply Rat.mul_nonneg _ b.pos
    unfold unit; split <;> decide
  rcases Batch.unique_price sep (Batch.inhabited m) I
      (fun _ => if Discount.touches b H then 2*b.weight else 0) with z | ⟨j,mj,yes,eq⟩
  · rw [z]; exact pos
  rw [eq]
  split
  · next hit =>
    have free : ¬hits (members anchors) (accepts b.mask) := by
      rintro ⟨v,mv,hv⟩
      exact skip j mj v mv (Zone.accepts_iff.mp (Bool.and_eq_true _ _ |>.mp yes).1 v hv).2.1
    have a : credit H anchors (accepts b.mask) := ⟨touched hit,free⟩
    rw [unit,if_pos a,Rat.one_mul]
    exact Rat.le_refl
  exact pos

theorem Panel.bound (d : Panel I A anchors fs amount jobs α H) (h : History I A lam fs s)
    (sep : Batch.Disjoint jobs) (skip : ∀ j ∈ jobs, ∀ v ∈ anchors, ¬ j.zone.vet v) (sub : H ⊆ H') :
    total (metric I) H - 2*prices fs (unit H' anchors) ≤ total amount jobs + α := by
  have p := d.price _ sub
  unfold allowance at p
  rw [Prune.Path.add_sum] at p
  have := collect h sep skip H'
  grind

def precision (I : Instance V) (jobs : List (Group V)) (η limit : Rat) (p₀ : Nat) :=
  2*((I.vertices.length : Rat)*limit/(p₀ : Rat)) + (jobs.length : Rat)*(8*Param.error I.vertices.length η)

theorem quote_sum (g : Mix.Grid I A x l r η limit m js) (pp : 0 < p₀)
    (sep : Batch.Disjoint jobs) (walks : Group V → Pairs V) :
    let fs := (run I A l).periods
    let gs := (run I A r).periods
    total (quoteAt I fs gs p₀ η walks) jobs ≤
      objective (metric I) (increments fs) 1 (jobs.flatMap walks) +
      Batch.missed I fs jobs walks + precision I jobs η limit p₀ := by
  let fs := (run I A l).periods
  let gs := (run I A r).periods
  have u : total (toll I fs p₀) jobs ≤ (I.vertices.length : Rat)*limit/(p₀ : Rat) :=
    Rat.le_trans (Batch.batch_error I fs sep p₀ pp)
      (Batch.error_bound (record I A g.sides.1).1 g.fixed g.diam pp)
  have v : total (toll I gs p₀) jobs ≤ (I.vertices.length : Rat)*limit/(p₀ : Rat) :=
    Rat.le_trans (Batch.batch_error I gs sep p₀ pp)
      (Batch.error_bound (record I A g.sides.2.2).1 g.fixed g.diam pp)
  have c (js : List (Group V)) (r : Rat) :
      total (fun _ => r) js = (js.length : Rat)*r := by
    induction js with
    | nil => change (0 : Rat) = 0*r; grind
    | cons j js ih => rw [total,List.length_cons,Rat.natCast_add,ih]; grind
  have le := Batch.compare_total I fs jobs walks
  dsimp only [Batch.missed,precision]
  unfold quoteAt
  rw [Prune.Path.add_sum,Prune.Path.add_sum,Prune.Path.add_sum,c]
  grind


end Series

end Restricted

end Orienteering.Growth.Completion
