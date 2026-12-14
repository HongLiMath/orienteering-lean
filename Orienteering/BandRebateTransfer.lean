import Orienteering.BandRebatePins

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

theorem anchor_fixed (links : Pivot.Links J A H vs φ c) : ∀ v ∈ vs, A v := by
  induction links with
  | start v p => simpa using p
  | add _ _ _ h ih => exact List.forall_mem_cons.mpr ⟨h,ih⟩

def after (d : List V × V) := d.1.filter fun v => decide (v ≠ d.2)

private theorem transfer_sum {old new u v h t b s l f a : Rat}
    (pay : l*(new-old)+u ≤ v+t)
    (shift : a = b+2*l*(new-old)) (step : f = h+s) :
    2*a+(f-4*v-(h-4*u)) ≤ 2*b+s+4*t := by grind

private theorem shift {a b c d e l r t : Rat} :
    a+2*(b+l*(r-c)-d-e) = a+2*(b+l*(t-c)-d-e)+2*l*(r-t) := by grind

/-- Raising the retained reward from the old row to the lower view
is paid out of first visits. The residual is supported only on cells
avoiding both the old survivors and the augmented virtual paths. -/
theorem transfer (J : Instance V) (x y : V) (A M : V → Bool) (ds : Pairs V)
    (m : Nat) (pos : 0 ≤ l) (C : Pairs V) (d : List V × V) :
    let H := rowArcs J x A M ds m l
    let fs := (Growth.run J A l).periods
    let old := Growth.Completion.keep J H fs
    Pivot.Links J A H vs φ c →
    2*line J x y A M ds m l vs (lower J d) +
      (charge J fs vs (H++C) - charge J fs vs H) ≤
    2*line J x y A M ds m l vs (value J old) +
      total (metric J) C + 4*prices fs (uncovered old (H++C) (after d)) := by
  intro H fs old links
  have hist := (record J A pos).1
  have pr := pruned hist H
  have pins : vs ⊆ old := fun {w} h => pr.fixed (anchor_fixed links w h)
  have add : ∀ w, onPath H w → onPath (H++C) w := by
    rintro w ⟨e,mem,t⟩
    exact ⟨e,List.mem_append.mpr (.inl mem),t⟩
  have pay := pay_fresh hist pr pins add (after d) pos
  exact transfer_sum pay shift (total_append (metric J) H C)

end
end Rebate
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
