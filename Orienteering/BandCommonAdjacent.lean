import Orienteering.BandCommonPrice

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

def tol (J : Instance V) (x : V) (m : Nat) :=
  (J.vertices.length:Rat)*mesh J x m + 4*Param.error J.vertices.length (mesh J x m)

theorem compare_only (J : Instance V) (fixed : A x)
    (pair : Consecutive (rates J A x m) l r) (X : List V) (pin : x ∈ Y) :
    Dist (prices (Growth.run J A l).periods (only X Y))
      (prices (Growth.run J A r).periods (only X Y))
      (2*Param.error J.vertices.length (mesh J x m)) := by
  have adj := adjacent J A x m pair
  have hit : ∀ w, J.d x w ≤ ((m+1:Nat):Rat) * mesh J x m := by
    intro w
    rw [Rat.mul_comm,mesh,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos m)))]
    exact cap_bound J x w
  exact endpoint_prices (js:=[job J A]) (limit:=cap J x) (.head _) pair fixed adj.tolerance hit
    (only_weights pin X)

theorem upper (J : Instance V) (fixed : A x)
    (pair : Consecutive (rates J A x m) l r)
    (pins : ∀ w, A w = true → w ∈ X) (G : Pairs V) :
    let left := (Growth.run J A l).periods
    let Y := Growth.Completion.keep J G (Growth.run J A r).periods
    costOn left Y - costOn left X ≤ l*(value J Y - value J X) + tol J x m := by
  intro left Y
  have pos := nonneg_rates J A x (ends pair).2
  have hist := (record J A pos).1
  have pr := pruned hist G
  have old := earlier_price hist pr fixed (adjacent J A x m pair) pins
  have f := (compare_only J fixed pair Y (pins _ fixed)).1
  have g := (compare_only J fixed pair X (pr.fixed fixed)).2
  rw [difference] at old ⊢
  have add {a b c d e k u : Rat} (p : c-d ≤ u+k) (q : a ≤ c+2*e)
      (r : d ≤ b+2*e) : a-b ≤ u+(k+4*e) := by grind
  exact add old f g

theorem bracket_cost (J : Instance V) (fixed : A x)
    (pair : Consecutive (rates J A x m) l r) (H G : Pairs V) :
    let left := (Growth.run J A l).periods
    let X := Growth.Completion.keep J H left
    let Y := Growth.Completion.keep J G (Growth.run J A r).periods
    let gain := l*(value J Y - value J X)
    gain ≤ costOn left Y - costOn left X ∧ costOn left Y - costOn left X ≤ gain + tol J x m := by
  intro left X Y gain
  have hl := (record J A (nonneg_rates J A x (ends pair).1)).1
  have hr := (record J A (nonneg_rates J A x (ends pair).2)).1
  exact ⟨Rebate.reward_growth hl (pruned hl H) (fun _ h => (pruned hr G).fixed h),
    upper J fixed pair (fun _ h => (pruned hl H).fixed h) G⟩

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
