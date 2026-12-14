import Orienteering.CutOmitted
import Orienteering.ParamPrices
import Orienteering.Levels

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


def Once (x y : V) (xs : List V) (flags : List (V → Bool)) :=
  ∃ f ∈ flags, ¬(f x = true ↔ f y = true) ∧ count (fun z => f z = true) (steps x y xs) = 1

omit [DecidableEq V] in
theorem none_good (c : Chain fs s x y ds) :
    total (excluded x y []) ds ≤ 0 := by
  have e : total (excluded x y []) ds = 0 := by
    refine Eq.trans (congr_total _ ?_) (sum_zero _)
    intro d m
    exact if_pos ⟨(c d m).2,rfl⟩
  rw [e]; exact Rat.le_refl

omit [DecidableEq V] in
theorem missed_le (x y : V) (ins : Pairs V) (ds : List (Atom V)) (flags : List (V → Bool)) :
    total (missed x y ins (fun d => Listed flags d.cell)) ds ≤ mass ds (skipped flags) := by
  apply sum_le
  intro d _
  have := d.nonneg
  simp only [missed,skipped]
  split <;> split <;> grind

omit [DecidableEq V] in
theorem blocked (h : ¬ Once x y xs flags) (ds : List (Atom V)) :
    Maximal x y [] (steps x y xs) (fun d => Listed flags d.cell) ds := by
  intro d _ gd listed one
  obtain ⟨f,m,eq⟩ := listed
  have same : (fun z => f z = true) = d.cell := funext fun z => propext (eq z)
  apply h
  refine ⟨f,m,?_,by rw [same]; exact one⟩
  rw [eq,eq]
  exact gd.1

/-- One precomputed table works at every multiplier up to its cap.
If an interval with no windows has no listed cut crossed just once,
then its interpolation cost is controlled. -/
theorem split_or_control (a : A x = true) (b : A y = true)
    (pos : 0 ≤ lam) (nn : 0 ≤ ρ) (close : closeToEnds I p x y ρ)
    (lg : Ledger I A lam (run I A lam).periods (run I A lam).last rows)
    (here : job (muted I p) A ∈ js) (cap : lam ≤ top limit js)
    (mesh : 0 ≤ η) (cover : ∀ z, I.d x z ≤ (m:Rat)*η) (xs : List V) :
    Once x y xs (catalog (muted I p) A js limit η m) ∨
    Control I.d (I.vertices.flatMap rows) x y xs [] (12*ρ + Param.error I.vertices.length η) := by
  let flags := catalog (muted I p) A js limit η m
  by_cases spl : Once x y xs flags
  · exact .inl spl
  right
  have eq : total (separation x y) (I.vertices.flatMap rows) =
      prices (run I A lam).periods (across x y) := lg.measure (across x y)
  by_cases big : 6*ρ < prices (run I A lam).periods (across x y)
  · obtain ⟨ls,lay,geo⟩ := layers a b pos nn close big lg
    have miss : mass ls (skipped flags) ≤ Param.error I.vertices.length η :=
      lay.skips here a pos cap mesh cover
    exact .inr ⟨steps x y xs,ls,_,_,_,ρ,_,_,0,_,.refl _,geo _,blocked spl ls,
      eq.trans (meet_total (record I A pos).1 a b),lay.height,none_good lay.chain,
      Rat.le_trans (missed_le ..) miss,by grind⟩
  left
  have := error_pos I.vertices.length mesh
  grind

end

end Orienteering.Growth.Cuts
