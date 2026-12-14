import Orienteering.BandArrivalTotal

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

def prior (J : Instance V) (A : V → Bool) (fs : List (Frame V)) (H F : Pairs V) :=
  prices fs (only (pins J A F) (pins J A H))

theorem combined (hist : History J A l fs s) (pin : A u)
    (m : (F,G) ∈ loop H u front) :
    opening J A fs (F,G) + prior J A fs H F ≤ prices fs (only front (pins J A H)) := by
  obtain ⟨i,v,_,ins⟩ := inserted J pin m
  have cap : pins J A G ⊆ pins J A H ++ front := order_subset J pin H front _ m
  have s : pins J A H ⊆ pins J A F := by
    intro w h
    rw [has] at h ⊢
    exact h.imp_right (Rebate.before m w)
  unfold opening prior
  rw [← Cuts.prices_add]
  apply Cuts.prices_le hist
  intro D
  have a := met_mono s D
  have b := met_mono (inside hist F) D
  have c := met_mono (pins_step ins) D
  have e := met_mono cap D
  have join : hits (members (pins J A H ++ front)) D ↔
      hits (members (pins J A H)) D ∨ hits (members front) D := by
    simp [hits,members,or_and_right,exists_or]
  rw [join] at e
  unfold only
  dsimp only
  repeat' first | split | (solve | decide | grind)

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
