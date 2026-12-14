import Orienteering.BandCommonUnion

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

omit [DecidableEq V] in
theorem touch_price (cover : ∀ v, v ∈ X) (G : Pairs V) (vs : List V)
    (D : Prune.Region V) :
    met (members X) D =
      met (members vs) D + unit G vs D + Rebate.missed G vs X D := by
  have va : hits (members vs) D → hits (members X) D := by
    rintro ⟨v,_,m⟩
    exact ⟨v,cover v,m⟩
  have vb : hits (onPath G) D → hits (members X) D := by
    rintro ⟨v,_,m⟩
    exact ⟨v,cover v,m⟩
  unfold met unit Rebate.missed Growth.Completion.credit
  split <;> split <;> split <;> split <;> grind

theorem miss_eq (fs : List (Frame V)) (cover : ∀ v, v ∈ X) (G : Pairs V) (vs : List V) :
    prices fs (met (members X)) =
      prices fs (met (members vs)) + prices fs (unit G vs) + prices fs (Rebate.missed G vs X) := by
  rw [← Growth.Cuts.prices_add,← Growth.Cuts.prices_add]
  exact congrArg (prices fs) (funext (touch_price cover G vs))

theorem miss_shift (J : Instance V) (fixed : A x)
    (pair : Consecutive (rates J A x m) l r) (G : Pairs V) (pin : ∃ v, v ∈ vs) (X : List V) :
    prices (Growth.run J A r).periods (Rebate.missed G vs X) ≤
    prices (Growth.run J A l).periods (Rebate.missed G vs X) +
      2*Param.error J.vertices.length (mesh J x m) := by
  have adj := adjacent J A x m pair
  have hit : ∀ w, J.d x w ≤ ((m+1:Nat):Rat) * mesh J x m := by
    intro w
    rw [Rat.mul_comm,mesh,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos m)))]
    exact cap_bound J x w
  have wgt : Weights (Rebate.missed G vs X) := by
    obtain ⟨v,mv⟩ := pin
    constructor
    · exact if_neg (fun h => h.2.1 ⟨v,mv,trivial⟩)
    intro D
    unfold Rebate.missed
    split <;> grind
  exact (endpoint_prices (js:=[job J A]) (limit:=cap J x) (.head _) pair fixed
    adj.tolerance hit wgt).2

theorem any_anchor (p : Pivot.Links J A H vs φ c) : ∃ v, v ∈ vs := by
  induction p with
  | start v _ => exact ⟨v,.head _⟩
  | add => exact ⟨_,.head _⟩

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
