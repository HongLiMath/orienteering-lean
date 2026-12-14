import Orienteering.BandRebateSum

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
namespace Rebate
open Classical
noncomputable section
variable {D : Prune.Region V} {d : List V × V}

/-- The two copies of the price to the next leaf and the detour
must be charged at the same time, in the same forest. -/
def signed (H C : Pairs V) (anchors : List V) (z v : V) (D : Prune.Region V) :=
  net H C anchors D + 2*across z v D

def localCost (J : Instance V) (fs : List (Frame V)) (H C : Pairs V)
    (anchors : List V) (z v : V) :=
  total (gap J fs) C + prices fs (signed H C anchors z v)

theorem signed_eq (fs : List (Frame V)) (H C : Pairs V) (anchors : List V) (z v : V) :
    prices fs (signed H C anchors z v) = prices fs (net H C anchors) +
      2*prices fs (across z v) := by
  have eq : signed H C anchors z v =
      fun D => net H C anchors D + (across z v D + across z v D) := by
    funext D
    unfold signed
    grind
  rw [eq,Growth.Cuts.prices_add,Growth.Cuts.prices_add]
  grind

theorem local_eq (J : Instance V) (fs : List (Frame V)) (H C : Pairs V)
    (anchors : List V) (z v : V) :
    charge J fs anchors (H++C)-charge J fs anchors H+2*prices fs (across z v) =
      localCost J fs H C anchors z v := by
  rw [split_extra,localCost,signed_eq,Rat.add_assoc]

omit [DecidableEq V] in
theorem cancels (new : introduced H es anchors D) (few : Prune.Path.count D es ≤ 2)
    (z v : V) : signed H es anchors z v D ≤ 0 := by
  have le := (Growth.Cuts.across_bounds z v D).2
  rw [signed,net,first,if_pos new]
  grind

omit [DecidableEq V] in
theorem saves_two (new : introduced H es anchors D) (few : Prune.Path.count D es ≤ 2)
    (same : across z v D = 0) : signed H es anchors z v D ≤ -2 := by
  rw [signed,net,first,if_pos new,same]
  grind

omit [DecidableEq V] in
theorem pays_four (new : introduced H es anchors D) (few : Prune.Path.count D es ≤ 4)
    (same : across z v D = 0) : signed H es anchors z v D ≤ 0 := by
  rw [signed,net,first,if_pos new,same]
  grind

end
end Rebate
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
