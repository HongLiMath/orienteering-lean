import Orienteering.BandRebateWalk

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

def seen (J : Instance V) (old : List V) (F : Pairs V) :=
  value J (Prefix.unionList F old)

def netCost (J : Instance V) (old : List V) (l : Rat) (H F : Pairs V) :=
  total (metric J) F - total (metric J) H - 4*l*(seen J old F - value J old)

theorem earned (hist : History J A l fs s) (pr : Pruned hist H xs)
    (links : Pivot.Links J A H vs φ c) (pos : 0 ≤ l)
    (add : ∀ w, onPath H w → onPath F w) :
    charge J fs vs F - charge J fs vs H ≤ netCost J xs l H F := by
  have pins : vs ⊆ xs := fun {w} m => pr.fixed (anchor_fixed links w m)
  have pay := pin_payment (ys:=Prefix.unionList F xs) hist pr pins add
    (fun z m => (Prefix.union_mem F xs z).mp m) pos
  have sub {a b c f l t r : Rat} (h : l*(t-r)+b ≤ f) :
      a-4*f-(c-4*b) ≤ a-c-4*l*(t-r) := by grind
  exact sub pay

omit [DecidableEq V] in
theorem before (m : (F,G) ∈ loop H u front) :
    ∀ w, onPath H w → onPath F w := by
  obtain ⟨C,e⟩ := suffix m
  rw [e]
  rintro w ⟨i,h,b⟩
  exact ⟨i,List.mem_append.mpr (.inl h),b⟩

end
end Rebate
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
