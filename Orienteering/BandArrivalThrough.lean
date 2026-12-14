import Orienteering.BandArrivalOffer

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

theorem pin_delay (hist : History J A l fs s) (anchor : A z) (F : Pairs V) (v : V) :
    delay (Growth.Completion.keep J F fs) fs v +
      prices fs (only [v] (pins J A F)) ≤ prices fs (across z v) := by
  let P := pins J A F
  let K := Growth.Completion.keep J F fs
  have h : delay K fs v ≤ delay P fs v := by
    apply Cuts.sum_le
    intro d m
    have a : Pivot.Contact.touches P d.before v → Pivot.Contact.touches K d.before v :=
      fun ⟨w,mw,h⟩ => ⟨w,inside hist F mw,h⟩
    have nn := (hist.snapshot m).delay
    unfold waiting
    grind
  have b : loss P fs v ≤ prices fs (across z v) := by
    apply Cuts.sum_le
    intro d m
    exact rate_le (hist.snapshot m).sound anchor (hist.snapshot m).delay
      ((has J A F z).mpr (.inl anchor)) v
  rw [loss_eq hist] at b
  exact Rat.le_trans (Rat.add_le_add_right.mpr h) b

theorem through (ins : Insert J A F W u v) (add : ∀ w, onPath H w → onPath F w) :
    prior J A fs H W = prior J A fs H F + prices fs (only [v] (pins J A F)) := by
  unfold prior
  rw [← Cuts.prices_add]
  apply congrArg (prices fs)
  funext D
  have t : hits (members (pins J A H)) D → hits (members (pins J A F)) D := by
    rintro ⟨w,mw,hit⟩
    exact ⟨w,(has ..).mpr (((has ..).mp mw).imp_right (add w)),hit⟩
  have eq : hits (members (pins J A W)) D ↔
      hits (members (pins J A F)) D ∨ hits (members [v]) D := by
    simp [hits,members,has,ins.pins,or_and_right,exists_or]
  unfold only
  simp only [eq]
  repeat' first | split | (solve | decide | grind)

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
