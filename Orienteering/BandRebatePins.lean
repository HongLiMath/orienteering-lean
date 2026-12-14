import Orienteering.BandRebateReward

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

theorem pay_fresh (hist : History J A l fs s) (pr : Pruned hist H xs)
    (pins : anchors ⊆ xs) (add : ∀ w, onPath H w → onPath F w) (ys : List V) (pos : 0 ≤ l) :
    l*(value J ys-value J xs) + prices fs (unit H anchors) ≤
      prices fs (unit F anchors) + prices fs (uncovered xs F ys) := by
  have bound := reward_growth (ys:=xs++ys) hist pr
    (fun _ m => List.mem_append.mpr (.inl (pr.fixed m)))
  have cover : value J ys ≤ value J (xs++ys) :=
    value_mono J (fun _ m => List.mem_append.mpr (.inr m))
  have mul := Rat.mul_le_mul_of_nonneg_left (show value J ys-value J xs ≤
      value J (xs++ys)-value J xs by grind) pos
  have more := Growth.Cuts.prices_le hist (extend_met pins (fun _ m => pr.used m) add ys)
  rw [Growth.Cuts.prices_add,Growth.Cuts.prices_add,Growth.Cuts.prices_add] at more
  grind

theorem pin_payment (hist : History J A l fs s) (pr : Pruned hist H xs)
    (pins : anchors ⊆ xs) (add : ∀ w, onPath H w → onPath F w)
    (all : ∀ w ∈ ys, w ∈ xs ∨ onPath F w) (pos : 0 ≤ l) :
    l*(value J ys-value J xs) + prices fs (unit H anchors) ≤ prices fs (unit F anchors) := by
  have eq : uncovered xs F ys = fun _ => 0 := by
    funext D
    apply if_neg
    rintro ⟨⟨w,m,hit⟩,no,miss⟩
    rcases all w m with left | right
    · exact no ⟨w,left,hit⟩
    exact miss ⟨w,right,hit⟩
  have le := pay_fresh hist pr pins add ys pos
  rw [eq,Param.prices_zero,Rat.add_zero] at le
  exact le

end
end Rebate
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
