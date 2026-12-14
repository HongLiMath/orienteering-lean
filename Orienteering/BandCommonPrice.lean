import Orienteering.BandRebateLimit

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep
variable {φ ψ : Prune.Region V → Rat} {C : Rat}
variable {q E extra : Nat} {sc : Scales (extra+3) (variationFactor q) E}
variable {F G : Pairs V} {front back : List V} {goal : Rat}
namespace Common
open Classical
noncomputable section
variable {D : Prune.Region V} {X Y : List V}

def costOn (fs : List (Frame V)) (X : List V) := prices fs (met (members X))

def only (X Y : List V) (D : Prune.Region V) : Rat :=
  if hits (members X) D ∧ ¬ hits (members Y) D then 1 else 0

omit [DecidableEq V] in
theorem only_weights (pin : x ∈ Y) (X : List V) : Weights (only X Y) := by
  constructor
  · exact if_neg (fun h => h.2 ⟨x,pin,trivial⟩)
  intro D
  unfold only
  split <;> grind

theorem difference (fs : List (Frame V)) (X Y : List V) :
    costOn fs X - costOn fs Y = prices fs (only X Y) - prices fs (only Y X) := by
  have id : (fun D => met (members X) D + only Y X D) =
      fun D => met (members Y) D + only X Y D := by
    funext D
    unfold met only
    split <;> split <;> split <;> split <;> grind
  have eq := congrArg (prices fs) id
  rw [Growth.Cuts.prices_add,Growth.Cuts.prices_add] at eq
  unfold costOn
  grind

theorem earlier_price (hist : History J A r fs s) (pr : Pruned hist G Y)
    (fixed : A x) (adj : Adjacent J l r (cap J x) η)
    (pins : ∀ w, A w = true → w ∈ X) :
    costOn fs Y - costOn fs X ≤ l*(value J Y - value J X) + (J.vertices.length:Rat)*η := by
  obtain ⟨rows,lg⟩ := hist.ledger
  have alloc := lg.earlier hist adj (hist.deadline fixed (cap_bound J x)) (X:=members X) pins
  have pay := ordinary_payment (F:=members Y) alloc (by
    intro w
    by_cases m : members Y w
    · exact .inl m
    exact .inr (.inl (pr.all.cover trivial m)))
  unfold costOn
  rw [lg.met_eq,lg.met_eq,Strip.same_value,Strip.same_value]
  exact pay

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
