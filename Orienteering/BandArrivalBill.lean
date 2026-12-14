import Orienteering.BandArrivalReserve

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

def budget (J : Instance V) (A : V → Bool) (x : V) (m : Nat) (l r : Rat) (H G : Pairs V) :=
  let Y := Growth.Completion.keep J G (Growth.run J A r).periods
  l*(value J Y - value J (both Y (pins J A H))) + rounding J x m

def gain (J : Instance V) (fs : List (Frame V)) (H F : Pairs V) :=
  let X := Growth.Completion.keep J H fs
  Rebate.seen J X F - value J X

def overhead (J : Instance V) (fs : List (Frame V)) (H F : Pairs V) (c : Rat) (v : V) :=
  2*c + (total (metric J) F-total (metric J) H) +
    4*idleTime (Growth.Completion.keep J F fs) fs v

private theorem account {c a b p t i j k g : Rat}
    (ind : a ≤ b-4*p) (dis : t = i+j) (used : j+p ≤ k) (paid : g ≤ p) :
    2*c+a+4*t+8*p ≤ 2*c+b+4*i+4*k ∧
    2*c+a+4*t+8*g ≤ 2*c+b+4*i+4*k := by grind

/-- Use each prior price first to bound the net cost of the earlier
insertions, then remove it from what remains available at this step. -/
theorem bill (fixed : A x) (pin : A u) (pair : Consecutive (rates J A x m) l r)
    (links : Pivot.Links J A H vs φ c)
    (mem : (F,W) ∈ loop H u (order J x y A H G r)) {i : V} (ins : Insert J A F W i v) :
    let fs := (Growth.run J A l).periods
    let due := overhead J fs H F c v + 4*budget J A x m l r H G
    waitFee J fs H F vs c v + 8*prior J A fs H F ≤ due ∧
    waitFee J fs H F vs c v + 8*(l*gain J fs H F) ≤ due := by
  intro fs due
  have h := (record J A (nonneg_rates J A x (ends pair).1)).1
  exact account (c:=c) (saved h (Rebate.before mem) links)
    (first h ins) (Rat.le_trans (combined h pin mem) (price_bound J fixed pair y H G))
    (retained h H F)

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
