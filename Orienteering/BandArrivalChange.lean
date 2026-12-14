import Orienteering.BandArrivalBill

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

theorem rises (hist : History J A l fs s) (ins : Insert J A F G u v)
    (start : pins J A H ⊆ pins J A F) :
    prior J A fs H F + opening J A fs (F,G) ≤ prior J A fs H G := by
  unfold opening prior
  rw [← Cuts.prices_add]
  apply Cuts.prices_le hist
  intro D
  have a := met_mono start D
  have b := met_mono (inside hist F) D
  have c := met_mono (pins_step ins) D
  unfold only
  dsimp only
  repeat' first | split | (solve | decide | grind)

theorem monotone (hist : History J A l fs s) (H : Pairs V) (ins : Insert J A F G u v) :
    prior J A fs H F ≤ prior J A fs H G := by
  apply Cuts.prices_le hist
  intro D
  have a := met_mono (pins_step ins) D
  unfold only
  repeat' first | split | (solve | decide | grind)

theorem initial (J : Instance V) (A : V → Bool) (fs : List (Frame V)) (H : Pairs V) :
    prior J A fs H H = 0 := by
  unfold prior
  rw [show only (pins J A H) (pins J A H) = fun _ => 0 by
    funext D; exact if_neg (fun h => h.2 h.1),Param.prices_zero]

theorem upper_bound (fixed : A x) (pin : A u) (pair : Consecutive (rates J A x m) l r)
    (H G : Pairs V) (y : V) :
    let fs := (Growth.run J A l).periods
    ∀ p ∈ loop H u (order J x y A H G r), prior J A fs H p.2 ≤ budget J A x m l r H G := by
  intro fs p mem
  have hist := (record J A (nonneg_rates J A x (ends pair).1)).1
  refine Rat.le_trans ?_ (price_bound J fixed pair y H G)
  apply Cuts.prices_le hist
  intro D
  have z := met_mono (order_subset J pin H _ _ mem) D
  have join : hits (members (pins J A H ++ order J x y A H G r)) D ↔
      hits (members (pins J A H)) D ∨ hits (members (order J x y A H G r)) D := by
    simp [hits,members,or_and_right,exists_or]
  rw [join] at z
  unfold only
  repeat' first | split | (solve | decide | grind)

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
