import Orienteering.BandArrivalSplit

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

private theorem account_tail {f p b c d t x y h a l k g : Rat}
    (a₁ : f+4*p ≤ 2*c+d+4*x)
    (a₂ : f+4*p ≤ 2*c+d+4*y)
    (a₃ : l*(k-g)+a ≤ p+b)
    (a₄ : y+2*b ≤ t) (eq : d = h) :
    f+4*l*(k-g)+4*a ≤ 2*c+h+2*t+2*x := by grind

/-- The entire right reward can be moved to the left hand side.
The only payment for vertices yet to be inserted is twice the
metric length from the inserted vertex to the end of the order. -/
theorem tail_bill (hist : History J A l fs s) (pos : 0 ≤ l)
    (fixed : A x) (last : A y) (pin : A u)
    (links : Pivot.Links J A H vs φ c)
    (mem : (F,W) ∈ loop H u (order J x y A H G r)) (k : Rat)
    (high : k ≤ reward J x y (rightWalk J x y A G r)) :
    let X := Growth.Completion.keep J H fs
    ∃ pre v tail i, order J x y A H G r = pre ++ v::tail ∧ Insert J A F W i v ∧
      ∀ z, A z → waitFee J fs H F vs c v + 4*l*(k-value J X) + 4*extraCost J A fs H ≤
        2*c+detour J u pre+2*length J v y tail+2*prices fs (across z v) := by
  intro X
  obtain ⟨pre,v,tail,i,eq,ins,cost,sub⟩ := split_loop J pin mem
  have preV : v ∈ pins J A W := (has ..).mpr ((ins.pins v).mpr (.inr rfl))
  have endY : y ∈ pins J A W := (has ..).mpr (.inl last)
  have cover : ∀ w ∈ order J x y A H G r, w ∈ pins J A W ∨ w ∈ tail := by
    intro w m
    rw [eq,List.mem_append,List.mem_cons] at m
    rcases m with h|rfl|h
    · exact .inl (pins_step ins (sub h))
    · exact .inl preV
    exact .inr h
  have hh : pins J A H ⊆ pins J A W := by
    intro w m
    apply pins_step ins
    rw [has] at m ⊢
    exact m.imp_right (Rebate.before mem w)
  refine ⟨pre,v,tail,i,eq,ins,?_⟩
  intro z anchor
  have left := full_charge hist links mem ins anchor
  have right := full_charge hist links mem ins last
  rw [across_symm y v] at right
  have diff : total (metric J) F-total (metric J) H = detour J u pre := by grind
  exact account_tail left right (premium hist pos fixed last hh G r k high)
    (tail_length hist preV endY cover) diff

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
