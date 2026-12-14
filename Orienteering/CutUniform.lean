import Orienteering.CutSample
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


/-- These are metric conditions, independent of rewards and of the
multiplier selected by the outer program. -/
def Covered (I : Instance V) (A : V → Bool) (t : Rat) (es : Pairs V) :=
  ∀ e ∈ es, Together I A t e.1 e.2

theorem Covered.joins (h : Covered I A t ins) (pn : 0 ≤ lam) (nn : 0 ≤ t) :
    Merged (sample I A lam t) ins :=
  fun e m => (h e m).merged pn nn

omit [DecidableEq V] in
theorem Covered.unchanged (h : Covered I A t ins) (p : V → Bool) :
    Covered (muted I p) A t ins :=
  fun e m => (h e m).transfer rfl

def AllPrices (I : Instance V) (A : V → Bool) (hi : Rat) (x y : V) (xs : List V)
    (ins : Pairs V) (B : Rat) :=
  ∀ lam, 0 ≤ lam → lam ≤ hi → ∀ rows,
    Ledger I A lam (run I A lam).periods (run I A lam).last rows →
    Control I.d (I.vertices.flatMap rows) x y xs ins B

theorem uniform_split (a : A x = true) (b : A y = true)
    (nn : 0 ≤ ρ) (close : closeToEnds I p x y ρ)
    (here : job (muted I p) A ∈ js)
    (mesh : 0 ≤ η) (cover : ∀ z, I.d x z ≤ (m:Rat)*η) (time : 0 ≤ t)
    (sub : ins.Sublist (steps x y xs))
    (merged : Covered I A t ins) (protect : Covered I A t H) :
    Around I x y ρ xs H (catalog (muted I p) A js limit η m) ∨
    AllPrices I A (top limit js) x y xs ins (12*ρ + 4*t + Param.error I.vertices.length η) := by
  by_cases cut : Around I x y ρ xs H (catalog (muted I p) A js limit η m)
  · exact .inl cut
  right
  intro lam pos cap rows lg
  exact (window_split a b pos nn close lg here cap mesh cover time sub
    ((merged.unchanged p).joins pos time) ((protect.unchanged p).joins pos time)).resolve_left cut

end

end Orienteering.Growth.Cuts
