import Orienteering.BandArrivalCharged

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
theorem compare_union (hist : History J A l fs s) (fixed : A x) (last : A y)
    (hh : pins J A H ⊆ pins J A W) (G : Pairs V) (r : Rat) :
    costOn fs (pins J A W ++ route x y (rightWalk J x y A G r)) ≤ costOn fs (pins J A W) +
      prices fs (only (order J x y A H G r) (pins J A W)) := by
  unfold costOn
  rw [← Cuts.prices_add]
  apply Cuts.prices_le hist
  intro D
  have a : hits (members (pins J A W ++ route x y (rightWalk J x y A G r))) D →
      hits (members (pins J A W)) D ∨ hits (members (order J x y A H G r)) D := by
    rintro ⟨w,mw,d⟩
    rcases List.mem_append.mp mw with h|mw
    · exact .inl ⟨w,h,d⟩
    rcases right_cover fixed last J H G r w mw with pin | mv
    · exact .inl ⟨w,hh ((has ..).mpr pin),d⟩
    exact .inr ⟨w,mv,d⟩
  unfold only met
  repeat' first | split | (solve | decide | grind)

def extraCost (J : Instance V) (A : V → Bool) (fs : List (Frame V)) (H : Pairs V) :=
  costOn fs (Growth.Completion.keep J H fs) - costOn fs (pins J A H)

theorem extra_nonneg (hist : History J A l fs s) (H : Pairs V) :
    0 ≤ extraCost J A fs H := by
  have h := increase hist (inside hist H)
  unfold extraCost
  grind

theorem premium (hist : History J A l fs s) (pos : 0 ≤ l) (fixed : A x) (last : A y)
    (hh : pins J A H ⊆ pins J A W) (G : Pairs V) (r k : Rat)
    (high : k ≤ reward J x y (rightWalk J x y A G r)) :
    let X := Growth.Completion.keep J H fs
    l*(k-value J X) + extraCost J A fs H ≤ prior J A fs H W +
      prices fs (only (order J x y A H G r) (pins J A W)) := by
  intro X
  have bound := compare_union hist fixed last hh G r
  have eq := exact_price hh fs
  let Z := route x y (rightWalk J x y A G r)
  let U := pins J A W ++ Z
  have cover : ∀ w, A w = true → w ∈ U :=
    fun w h => List.mem_append.mpr (.inl ((has ..).mpr (.inl h)))
  have le := Rebate.reward_growth hist (pruned hist H) cover
  have us : k ≤ value J U := Rat.le_trans high
    (value_mono J (fun _ m => List.mem_append.mpr (.inr m)))
  have mul := Rat.mul_le_mul_of_nonneg_left us pos
  unfold extraCost prior costOn
  unfold costOn at bound eq
  dsimp only [X,U,Z] at *
  grind

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
