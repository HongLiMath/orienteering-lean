import Orienteering.BandArrivalPrior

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

theorem saved (hist : History J A l fs s) (add : ∀ w, onPath H w → onPath F w)
    (links : Pivot.Links J A H vs φ c) :
    charge J fs vs F - charge J fs vs H ≤
      total (metric J) F - total (metric J) H - 4*prior J A fs H F := by
  have one (D : Prune.Region V) :
      unit H vs D + only (pins J A F) (pins J A H) D ≤ unit F vs D := by
    have go : hits (onPath H) D → hits (onPath F) D :=
      fun ⟨z,m,a⟩ => ⟨z,add z m,a⟩
    have old : hits (onPath H) D → hits (members (pins J A H)) D :=
      fun ⟨z,m,a⟩ => ⟨z,(has ..).mpr (.inr m),a⟩
    have step : hits (members (pins J A F)) D →
        hits (members (pins J A H)) D ∨ hits (onPath F) D := by
      rintro ⟨z,m,a⟩
      rcases (has J A F z).mp m with active|used
      · exact .inl ⟨z,(has ..).mpr (.inl active),a⟩
      exact .inr ⟨z,used,a⟩
    have anchor : hits (members vs) D → hits (members (pins J A H)) D :=
      fun ⟨z,m,a⟩ => ⟨z,(has ..).mpr (.inl (Rebate.anchor_fixed links z m)),a⟩
    unfold unit Growth.Completion.credit only
    repeat' first | split | (solve | decide | grind)
  have le := Cuts.prices_le hist one
  rw [Cuts.prices_add] at le
  unfold charge prior
  grind

theorem retained (hist : History J A l fs s) (H F : Pairs V) :
    let X := Growth.Completion.keep J H fs
    l*(Rebate.seen J X F-value J X) ≤ prior J A fs H F := by
  intro X
  let U := Prefix.unionList F X
  have pr := pruned hist H
  have price := Rebate.reward_growth (ys:=U) hist pr
    (fun w m => (Prefix.union_mem F X w).mpr (.inl (pr.fixed m)))
  have one (D : Prune.Region V) :
      met (members U) D ≤ met (members X) D + only (pins J A F) (pins J A H) D := by
    have base := met_mono (inside hist H) D
    have arch : hits (members U) D →
        hits (members X) D ∨ hits (members (pins J A F)) D := by
      rintro ⟨z,m,a⟩
      rcases (Prefix.union_mem F X z).mp m with old|now
      · exact .inl ⟨z,old,a⟩
      exact .inr ⟨z,(has ..).mpr (.inr now),a⟩
    unfold met only
    repeat' first | split | (solve | decide | grind)
  have le := Cuts.prices_le hist one
  rw [Cuts.prices_add] at le
  change l*(value J U-value J X) ≤ _
  unfold prior
  grind

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
