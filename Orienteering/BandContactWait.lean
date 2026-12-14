import Orienteering.PivotWaiting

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

theorem contact_fee_le (hist : History J A l fs s) (fixed : A z)
    (H F : Pairs V) (vs : List V) (c : Rat) (v : V) :
    contactFee J fs H F vs c v ≤ insertion J fs H F vs c z v := by
  have le := dominated hist fixed F v
  unfold contactFee insertion
  grind

/-- Charge the insertion once, before choosing a leaf. The old pruned
set is that of the current prefix F, not necessarily the initial H. -/
def waitFee (J : Instance V) (fs : List (Frame V)) (H F : Pairs V)
    (vs : List V) (c : Rat) (v : V) :=
  2*c+(charge J fs vs F-charge J fs vs H)+
    4*delay (Growth.Completion.keep J F fs) fs v

theorem wait_bound (move : Insert J A F G u v) (fixed : A x) (y : V) (pos : 0 ≤ l)
    {d : List V × V} (md : d ∈ views J x y A l F G) (H : Pairs V)
    (vs : List V) (c : Rat) :
    let fs := (Growth.run J A l).periods
    contactFee J fs H F vs c d.2 ≤ waitFee J fs H F vs c v := by
  intro fs
  obtain ⟨live,gone,_⟩ := all_views move fixed y pos md
  have le := delay_le move (record J A pos).1 fixed (Growth.connected J pos fixed) live gone
  unfold contactFee waitFee
  grind

theorem prefix_wait (J : Instance V) (pin : A u) (fixed : A x)
    (pos : 0 ≤ l) (m : (F,G) ∈ loop H u front)
    (links : Pivot.Links J A H vs φ c) :
    let fs := (Growth.run J A l).periods
    let X := Growth.Completion.keep J H fs
    let K := Growth.Completion.keep J F fs
    ∃ v ∈ front, ∀ y, ∀ d ∈ views J x y A l F G,
      contactFee J fs H F vs c d.2 ≤
        2*c + Rebate.prefixPeak J X l u front + 4*delay K fs v := by
  intro fs X K
  obtain ⟨i,v,mv,step⟩ := inserted J pin m
  have hist := (record J A pos).1
  have pr := pruned hist H
  have cost := Rebate.earned hist pr links pos (Rebate.before m)
  have pk := Rebate.peak_bound J l X (pr.fixed pin) (fun _ h => pr.used h) m
  refine ⟨v,mv,?_⟩
  intro y d md
  have paid := wait_bound step fixed y pos md H vs c
  unfold waitFee at paid
  have bound {a b c d e f : Rat} (h : a ≤ b) (g : b ≤ c) (k : d ≤ 2*f+a+4*e) :
      d ≤ 2*f+c+4*e := by grind
  exact bound cost pk paid

end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
