import Orienteering.CutCharge
import Orienteering.ParamPrices

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

open Param Classical
variable {g : Region V → Rat} {η : Rat}

open Prune.Path
noncomputable section
variable {Q : Region V} {D : Region V} {μ : V → V → Rat} {o : Offer V}

variable {v : V} {ρ : Rat}

open Trim

variable {ds levels : List (Atom V)} {aa bb : Atom V} {rows : V → List (Atom V)}

variable {F : Rat → Rat} {offset : Rat}

variable {l r limit : Rat} {js : List Job} {rs : List Rat} {flags : List (V → Bool)}

variable {xs : List V} {ins outs : Pairs V}

variable {ys vs ls rs₀ : List V} {f : V → Bool} {a : V} {R γ : Rat}

variable {i j : V} {lo hi : List V}

open Completion.Restricted Completion.Mix
variable {step : Frame V} {H : Pairs V}

/-- The list of pairs to keep on one side can be larger than the
edge set whose slack is used inside the windows. Both are drawn from
blocks that have merged by the sampling time in the core. -/
theorem window_split (a : A x = true) (b : A y = true)
    (pos : 0 ≤ lam) (nn : 0 ≤ ρ) (close : closeToEnds I p x y ρ)
    (lg : Ledger I A lam (run I A lam).periods (run I A lam).last rows)
    (here : job (muted I p) A ∈ js) (cap : lam ≤ top limit js)
    (mesh : 0 ≤ η) (cover : ∀ z, I.d x z ≤ (m:Rat)*η) (time : 0 ≤ t)
    (sub : ins.Sublist (steps x y xs))
    (merged : Merged (sample (muted I p) A lam t) ins)
    (protect : Merged (sample (muted I p) A lam t) H) :
    Around I x y ρ xs H (catalog (muted I p) A js limit η m) ∨
    Control I.d (I.vertices.flatMap rows) x y xs ins (12*ρ + 4*t + Param.error I.vertices.length η) := by
  let flags := catalog (muted I p) A js limit η m
  by_cases spl : Around I x y ρ xs H flags
  · exact .inl spl
  right
  have eq : total (separation x y) (I.vertices.flatMap rows) =
      prices (run I A lam).periods (across x y) := lg.measure (across x y)
  by_cases big : 6*ρ < prices (run I A lam).periods (across x y)
  · obtain ⟨ls,lay,geo⟩ := layers a b pos nn close big lg
    have miss : mass ls (skipped flags) ≤ Param.error I.vertices.length η :=
      lay.skips here a pos cap mesh cover
    have ht := heights a b pos nn p big
    have ok : ∀ d ∈ ls, 0 < d.price → ClearEnds I x y ρ d.cell :=
      fun _ m pn => lay.clear (I := muted I p) (record (muted I p) A pos).1 ht m pn
    obtain ⟨outs,split⟩ := remaining sub
    let q := sample (muted I p) A lam t
    have unused : mass ls (broken q) ≤ 2*t := lay.broken_le pos time
    have width := charged lay.chain merged flags
    refine .inr ⟨outs,ls,eligible q flags,_,_,ρ,_,_,_,_,split,geo _,
      blocked_around spl split ok protect,eq.trans (meet_total (record I A pos).1 a b),
      lay.height,Rat.le_refl,Rat.le_refl,?_⟩
    change 12*ρ + 2*total (excluded x y ins) ls +
      total (missed x y ins (eligible q flags)) ls ≤ _
    unfold q at unused ⊢
    grind
  left
  have := error_pos I.vertices.length mesh
  grind

end

end Orienteering.Growth.Cuts
