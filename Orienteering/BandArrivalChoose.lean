import Orienteering.BandArrivalSelect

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

def share (J : Instance V) (A : V → Bool) (x : V) (m : Nat) (l r : Rat)
    (H G : Pairs V) (u y : V) (Q : Pairs V × Pairs V → Prop) :=
  budget J A x m l r H G / (factor Q (loop H u (order J x y A H G r))-1)

theorem reduced {c t a b i d p g : Rat}
    (save : t ≤ a-4*p) (eq : d = i+b) (hit : b ≤ p+g) :
    2*c+t+4*d ≤ 2*c+a+4*i+4*g := by grind

theorem choose (fixed : A x) (pin : A u) (pair : Consecutive (rates J A x m) l r)
    (links : Pivot.Links J A H vs φ c)
    (hit : ∃ p ∈ loop H u (order J x y A H G r), Q p) :
    let fs := (Growth.run J A l).periods
    ∃ p ∈ loop H u (order J x y A H G r), Q p ∧
      ∃ v ∈ order J x y A H G r, ∃ i, Insert J A p.1 p.2 i v ∧
        waitFee J fs H p.1 vs c v ≤ overhead J fs H p.1 c v +
          4*share J A x m l r H G u y Q := by
  intro fs
  have h := (record J A (nonneg_rates J A x (ends pair).1)).1
  obtain ⟨⟨F,W⟩,mem,good,le⟩ :=
    select h (loop_seq J pin H _) hit (upper_bound fixed pin pair H G y)
  obtain ⟨i,v,mv,ins⟩ := inserted J pin mem
  exact ⟨(F,W),mem,good,v,mv,i,ins,
    reduced (c:=c) (saved h (Rebate.before mem) links) (first h ins) le⟩

def serves (J : Instance V) (A : V → Bool) (x y : V) (l k : Rat)
    (p : Pairs V × Pairs V) :=
  ∃ d ∈ views J x y A l p.1 p.2, lower J d < k ∧ k ≤ value J d.1

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
