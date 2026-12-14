import Orienteering.BandArrivalRange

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
open Pivot.Contact
namespace Arrival
variable {d : Frame V} {K Z₀ : List V} {W : Pairs V}

def rounding (J : Instance V) (x : V) (m : Nat) :=
  (J.vertices.length:Rat)*mesh J x m + 2*Param.error J.vertices.length (mesh J x m)

theorem price_bound (J : Instance V) (fixed : A x)
    (pair : Consecutive (rates J A x m) l r) (y : V) (H G : Pairs V) :
    let fs := (Growth.run J A l).periods
    let K := Growth.Completion.keep J G (Growth.run J A r).periods
    let Y := both K (pins J A H)
    prices fs (only (order J x y A H G r) (pins J A H)) ≤
      l*(value J K - value J Y) + rounding J x m := by
  intro fs K Y
  have hr := nonneg_rates J A x (ends pair).2
  have right := (record J A hr).1
  let p := pins J A H
  let w := order J x y A H G r
  have base : x ∈ p := (has ..).mpr (.inl fixed)
  have pr := pruned right G
  have step := (compare_only J fixed pair w base).1
  have bill := credits right w p K
  have ok := order_cost J fixed hr y H G
  have take : ∀ z, A z = true → z ∈ Y := fun z h =>
    (mem_both K p z).mpr ⟨pr.fixed h,(has ..).mpr (.inl h)⟩
  have last := earlier_price right pr fixed (adjacent J A x m pair) take
  have join {o a b t c d e q g : Rat} (le : o ≤ a) (dist : a ≤ b+2*t)
      (h : b+c ≤ d) (i : d ≤ e) (j : e-c ≤ q+g) : o ≤ q+(g+2*t) := by grind
  exact join Rat.le_refl step bill ok last


/-- A single charge against the right forest for the entire left-hand
insertion sequence. The term for the multiplier grid occurs once. -/
theorem all_insertions (J : Instance V) (fixed : A x) (pin : A u)
    (pair : Consecutive (rates J A x m) l r) (y : V) (H G : Pairs V) :
    let fs := (Growth.run J A l).periods
    let K := Growth.Completion.keep J G (Growth.run J A r).periods
    let Y := both K (pins J A H)
    total (opening J A fs) (loop H u (order J x y A H G r)) ≤
      l*(value J K - value J Y) + rounding J x m := by
  exact Rat.le_trans (scan (record J A (nonneg_rates J A x (ends pair).1)).1 pin H _)
    (price_bound J fixed pair y H G)

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
