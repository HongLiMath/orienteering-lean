import Orienteering.CutBuffer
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


def Spaced (I : Instance V) (x y : V) (ρ : Rat) (xs : List V) (flags : List (V → Bool)) :=
  ∃ f ∈ flags, ¬(f x = true ↔ f y = true) ∧
    count (fun z => f z = true) (steps x y xs) = 1 ∧ ClearEnds I x y ρ (fun z => f z = true)

omit [DecidableEq V] in
theorem missed_positive (x y : V) (ins : Pairs V) (ds : List (Atom V)) (flags : List (V → Bool)) :
    total (missed x y ins (fun d => 0 < d.price ∧ Listed flags d.cell)) ds ≤ mass ds (skipped flags) := by
  apply sum_le
  intro d _
  have := d.nonneg
  simp only [missed,skipped]
  split <;> split <;> grind

omit [DecidableEq V] in
theorem blocked_spaced (h : ¬ Spaced I x y ρ xs flags)
    (ok : ∀ d ∈ ds, 0 < d.price → ClearEnds I x y ρ d.cell) :
    Maximal x y [] (steps x y xs) (fun d => 0 < d.price ∧ Listed flags d.cell) ds := by
  intro d m gd listed one
  obtain ⟨pos,f,u,eq⟩ := listed
  have same : (fun z => f z = true) = d.cell := funext fun z => propext (eq z)
  apply h
  refine ⟨f,u,?_,by rw [same]; exact one,by rw [same]; exact ok _ m pos⟩
  rw [eq,eq]
  exact gd.1

theorem spaced_split (a : A x = true) (b : A y = true)
    (pos : 0 ≤ lam) (nn : 0 ≤ ρ) (close : closeToEnds I p x y ρ)
    (lg : Ledger I A lam (run I A lam).periods (run I A lam).last rows)
    (here : job (muted I p) A ∈ js) (cap : lam ≤ top limit js)
    (mesh : 0 ≤ η) (cover : ∀ z, I.d x z ≤ (m:Rat)*η) (xs : List V) :
    Spaced I x y ρ xs (catalog (muted I p) A js limit η m) ∨
    Control I.d (I.vertices.flatMap rows) x y xs [] (12*ρ + Param.error I.vertices.length η) := by
  let flags := catalog (muted I p) A js limit η m
  by_cases spl : Spaced I x y ρ xs flags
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
    exact .inr ⟨steps x y xs,ls,_,_,_,ρ,_,_,0,_,.refl _,geo _,blocked_spaced spl ok,
      eq.trans (meet_total (record I A pos).1 a b),lay.height,none_good lay.chain,
      Rat.le_trans (missed_positive ..) miss,by grind⟩
  left
  have := error_pos I.vertices.length mesh
  grind

end

end Orienteering.Growth.Cuts
