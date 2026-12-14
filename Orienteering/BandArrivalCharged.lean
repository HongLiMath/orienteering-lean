import Orienteering.BandArrivalThrough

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

variable {T : List V} {gs : List (Frame V)}

theorem full_charge (hist : History J A l fs s) (links : Pivot.Links J A H vs φ c)
    (mem : (F,W) ∈ loop H u front) {i : V} (ins : Insert J A F W i v) (fixed : A z) :
    waitFee J fs H F vs c v + 4*prior J A fs H W ≤
      2*c + (total (metric J) F-total (metric J) H) + 4*prices fs (across z v) := by
  have a := saved hist (Rebate.before mem) links
  have b := pin_delay hist fixed F v
  rw [through ins (Rebate.before mem)]
  unfold waitFee
  grind

/-- This identity uses the forced sets alone, regardless of how much
of the rest of the old forest disappears after the insertion. -/
theorem exact_price (sub : X ⊆ Y) (fs : List (Frame V)) :
    costOn fs X + prices fs (only Y X) = costOn fs Y := by
  unfold costOn
  rw [← Cuts.prices_add]
  apply congrArg (prices fs)
  funext D
  have a := met_mono sub D
  unfold only met
  repeat' first | split | (solve | decide | grind)

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
