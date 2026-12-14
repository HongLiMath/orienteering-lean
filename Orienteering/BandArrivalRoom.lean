import Orienteering.BandArrivalRoute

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

variable {ps : List (Pairs V × Pairs V)} {Q : Pairs V × Pairs V → Prop} {N b₀ : Rat}

def roomy (I J : Instance V) (A : V → Bool) (a x y : V) (H : Pairs V)
    (c l R k saving b₀ : Rat) (p : Pairs V × Pairs V) :=
  let fs := (Growth.run J A l).periods
  ∃ i v, Insert J A p.1 p.2 i v ∧ ∃ d ∈ views J x y A l p.1 p.2,
    k ≤ value J d.1 ∧
    I.d a y - I.d a x + saving + 2*(beta R/8) + overhead J fs H p.1 c v + 4*b₀ ≤
      total (metric I) H + 4*l*(k-lower J d)

theorem spend (fixed : A x) (pin : A u) (pair : Consecutive (rates J A x m) l r)
    (links : Pivot.Links J A H vs φ c)
    (hit : ∃ p ∈ loop H u (order J x y A H G r), Q p)
    (amount : budget J A x m l r H G ≤ (factor Q (loop H u (order J x y A H G r))-1)*b₀) :
    let fs := (Growth.run J A l).periods
    ∃ p ∈ loop H u (order J x y A H G r), Q p ∧
      ∀ i v, Insert J A p.1 p.2 i v →
      waitFee J fs H p.1 vs c v ≤ overhead J fs H p.1 c v + 4*b₀ := by
  intro fs
  have hist := (record J A (nonneg_rates J A x (ends pair).1)).1
  obtain ⟨⟨F,W⟩,mem,good,le⟩ :=
    select hist (loop_seq J pin H _) hit (upper_bound fixed pin pair H G y)
  have sub {a b d : Rat} (h : a ≤ (b-1)*d) (gt : 1 < b) : a/(b-1) ≤ d := by
    have pos : 0 < b-1 := by grind
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [Rat.div_mul_cancel (Rat.ne_of_gt pos),Rat.mul_comm d]
    exact h
  have step := sub amount (factor_large hit)
  have bound := Rat.le_trans le (Rat.add_le_add_left.mpr step)
  refine ⟨(F,W),mem,good,?_⟩
  intro i v ins
  exact reduced (c:=c) (saved hist (Rebate.before mem) links) (first hist ins) bound

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
