import Orienteering.BandArrivalLocal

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

theorem loss_eq (hist : History J A l fs s) (K : List V) (v : V) :
    loss K fs v = delay K fs v + prices fs (only [v] K) := by
  unfold loss Pivot.Contact.delay prices
  rw [← add_sum]
  apply congr_total
  intro d m
  rw [first_period (hist.snapshot m).sound]
  by_cases hit : Pivot.Contact.touches K d.before v
  · simp only [Pivot.Contact.rate,units,waiting,hit,if_true,Rat.zero_add]
    exact Rat.zero_mul _
  by_cases live : d.before.active v
  · simp only [Pivot.Contact.rate,units,waiting,hit,live,State.increase,if_false,if_true]
    change 2*d.move.1 = _
    grind
  simp only [Pivot.Contact.rate,units,waiting,hit,live,State.increase,if_false]
  change 1*d.move.1 = _
  grind

theorem distance (hist : History J A l fs s) (anchor : A z) (F : Pairs V) (v : V) :
    let K := Growth.Completion.keep J F fs
    delay K fs v + prices fs (only [v] K) ≤ J.d z v := by
  intro K
  rw [← loss_eq hist]
  exact Rat.le_trans (dominated hist anchor F v) (hist.feasible z v)

theorem local_delay (fixed : A x) (pair : Consecutive (rates J A x m) l r)
    (H F G : Pairs V) (y : V) (mem : v ∈ order J x y A H G r) :
    let fs := (Growth.run J A l).periods
    let gs := (Growth.run J A r).periods
    let K := Growth.Completion.keep J F fs
    let Y := Growth.Completion.keep J G gs
    delay K fs v ≤ idleTime K fs v + l*localGain J gs K [v] Y + rounding J x m := by
  intro fs gs K Y
  have h := (record J A (nonneg_rates J A x (ends pair).1)).1
  have sub : [v] ⊆ order J x y A H G r := by
    intro w mw
    obtain rfl := List.mem_singleton.mp mw
    exact mem
  have a := local_price (K:=K) fixed pair H G y (fun _ h' => (pruned h F).fixed h') sub
  rw [delay_split h,Rat.add_assoc]
  exact Rat.add_le_add_left.mpr a

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
