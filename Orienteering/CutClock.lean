import Orienteering.CutNear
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


/-- The price paid by x until it first meets y or v. -/
def priorTo (x y v : V) (D : Region V) : Rat :=
  if D x ∧ ¬D y ∧ ¬D v then 1 else 0

def firstTime (fs : List (Frame V)) (x y v : V) := prices fs (priorTo x y v)
def meetTime (fs : List (Frame V)) (x y : V) := firstTime fs x y y

omit [DecidableEq V] in
theorem priorTo_weights (x y v : V) : Weights (priorTo x y v) := by
  constructor
  · simp [priorTo,Prune.full]
  intro D; unfold priorTo; split <;> grind

theorem priorTo_period (a : Sound I A s) (fixed : A x = true) (t : Rat) (y v : V) :
    period s t (priorTo x y v) = if s.rep x = s.rep y ∨ s.rep x = s.rep v then 0 else t := by
  split
  · next joined =>
    refine Eq.trans (congr_total s.roots ?_) (sum_zero _)
    intro r _
    have n : ¬(s.cell r x ∧ ¬s.cell r y ∧ ¬s.cell r v) := by unfold State.cell; grind
    rw [priorTo,if_neg n,Rat.zero_mul]
  · next sep =>
    have e : period s t (priorTo x y v) = period s t (atPoint x) := by
      apply congr_total
      intro r _
      unfold priorTo atPoint State.cell
      split <;> split <;> grind
    rw [e,vertex_period a]
    exact if_pos (always_active a fixed)

theorem first_later (I : Instance V) (p : V → Bool) (fixed : A x = true)
    (pos : 0 ≤ lam) (y v : V) :
    firstTime (run I A lam).periods x y v ≤ firstTime (run (muted I p) A lam).periods x y v := by
  apply compare_prices fixed pos (priorTo_weights ..)
  intro t nn
  obtain ⟨_,_,big⟩ := sample_course I fixed pos nn
  obtain ⟨_,_,low⟩ := sample_course (muted I p) fixed pos nn
  have ref := (mute_order I p fixed pos nn).refines
  rw [rate,rate,priorTo_period big.sound fixed,priorTo_period (course_of_muted low).sound fixed]
  split
  · split <;> grind
  · next different =>
    rw [if_neg (fun h => different (h.imp (fun e => ref e) (fun e => ref e)))]
    exact Rat.le_refl

theorem meet_symm (h : History I A lam fs s) (a : A x = true) (b : A y = true) :
    meetTime fs x y = meetTime fs y x := by
  induction h with
  | beginRun => rfl
  | event old _ ih =>
    unfold meetTime firstTime at ih ⊢
    rw [prices_next,prices_next,ih,priorTo_period old.sound a,priorTo_period old.sound b]
    split <;> split <;> grind

theorem meet_total (h : History I A lam fs s) (a : A x = true) (b : A y = true) :
    prices fs (across x y) = 2*meetTime fs x y := by
  have e : across x y = fun D => priorTo x y y D + priorTo y x x D := by
    funext D
    unfold across indicator priorTo
    split <;> split <;> split <;> grind
  rw [e,prices_add]
  change meetTime fs x y + meetTime fs y x = _
  rw [meet_symm h b a]
  grind

end

end Orienteering.Growth.Cuts
