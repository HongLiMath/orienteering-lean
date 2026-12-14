import Orienteering.BandRebateCells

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

theorem price_four (fs : List (Frame V)) (f : Prune.Region V → Rat) :
    prices fs (fun D => 4*f D) = 4*prices fs f := by
  have h : (fun D => 4*f D) = (fun D => (f D+f D)+(f D+f D)) := by
    funext D
    grind
  rw [h,Growth.Cuts.prices_add,Growth.Cuts.prices_add]
  grind

def gap (J : Instance V) (fs : List (Frame V)) (e : V × V) :=
  J.d e.1 e.2 - prices fs (across e.1 e.2)

theorem gap_sum (J : Instance V) (fs : List (Frame V)) (C : Pairs V) :
    total (gap J fs) C + prices fs (fun D => Prune.Path.count D C) = total (metric J) C := by
  have sw : prices fs (fun D => Prune.Path.count D C) =
      total (fun e => prices fs (across e.1 e.2)) C := by
    unfold prices
    simp only [incidence_swap]
    exact Growth.swap fs C (fun f e => period f.before f.move.1 (across e.1 e.2))
  rw [sw,← add_sum]
  apply congr_total
  intro e _
  unfold gap metric
  grind

def net (H C : Pairs V) (anchors : List V) (D : Prune.Region V) :=
  Prune.Path.count D C - 4*first H C anchors D

theorem net_eq (fs : List (Frame V)) (H C : Pairs V) (anchors : List V) :
    prices fs (net H C anchors) + 4*prices fs (first H C anchors) =
    prices fs (fun D => Prune.Path.count D C) := by
  rw [← price_four,← Growth.Cuts.prices_add]
  apply congrArg (prices fs)
  funext D
  unfold net
  grind

theorem split_extra (J : Instance V) (fs : List (Frame V)) (H C : Pairs V) (anchors : List V) :
    charge J fs anchors (H++C)-charge J fs anchors H =
    total (gap J fs) C + prices fs (net H C anchors) := by
  rw [extra_exact]
  have := gap_sum J fs C
  have := net_eq fs H C anchors
  grind

end
end Rebate
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
