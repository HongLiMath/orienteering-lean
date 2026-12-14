import Orienteering.CutRaw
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


/-- These cuts are used only in the proof. Each is a block of the
muted instance. Tests for whether a cut is listed can thus be performed
without knowing the full set of prizes. -/
structure Layers (fs gs : List (Frame V)) (q : State V) (x y : V)
    (ρ : Rat) (ls : List (Atom V)) : Prop where
  chain : Chain gs q x y ls
  bound : ∀ g, (∀ D, 0 ≤ g D) → mass ls g ≤ prices gs (restrictTo x y g)
  law : ∀ v w, load ls (v,w) = gap (contracted fs gs x y ρ v) (contracted fs gs x y ρ w)
  height : total Atom.price ls = 2*meetTime fs x y - 6*ρ

theorem contract_chain (h : History I A lam gs q) (x y : V) (fs : List (Frame V)) (ρ : Rat)
    (ht : Range (meetTime fs x y) (prices gs (across x y)) ρ) :
    ∃ ls, Layers fs gs q x y ρ ls := by
  let T := meetTime fs x y
  let H := prices gs (across x y)
  obtain ⟨rows,lg⟩ := h.ledger
  have inc : Contracts (coord T H ρ) := fun _ _ le => transformed ht le
  obtain ⟨ls,c,sub,law⟩ := ordered_shrink h (raw_chain lg x y) inc (limits ht).1
  have eq (v w) : load ls (v,w) = gap (contracted fs gs x y ρ v) (contracted fs gs x y ρ w) := by
    rw [law,raw_load lg,raw_load lg]
    rfl
  refine ⟨ls,c,?_,eq,?_⟩
  · intro g pos
    rw [← raw_prices lg]
    exact sub g pos
  rw [← chain_sum c,eq]
  unfold contracted
  rw [(ends_at gs x y).1,(ends_at gs x y).2,(limits ht).1,(limits ht).2.1]
  have gt := ht.height
  unfold gap
  split <;> grind

theorem layers (a : A x = true) (b : A y = true)
    (pos : 0 ≤ lam) (nn : 0 ≤ ρ) (close : closeToEnds I p x y ρ)
    (big : 6*ρ < prices (run I A lam).periods (across x y))
    (lg : Ledger I A lam (run I A lam).periods (run I A lam).last rows) :
    let fs := (run I A lam).periods
    let r := run (muted I p) A lam
    ∃ ls, Layers fs r.periods r.last x y ρ ls ∧ ∀ outs,
      Coordinates I.d (I.vertices.flatMap rows) ls x y outs
        (meetTime fs x y) (prices r.periods (across x y)) ρ (coordinate fs x y)
          (coordinate r.periods x y) := by
  obtain ⟨ls,lay⟩ := contract_chain (record (muted I p) A pos).1 x y _ _ (heights a b pos nn p big)
  refine ⟨ls,lay,?_⟩
  exact coordinates a b pos nn close big lg (fun v w => by rw [lay.law]; exact Rat.le_refl)

end

end Orienteering.Growth.Cuts
