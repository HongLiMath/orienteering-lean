import Orienteering.BandArrivalSupport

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

theorem subset_price (hist : History J A r gs s) (K T Y : List V) :
    prices gs (only T K) + costOn gs (restOf gs K T Y) ≤ costOn gs (T++Y) := by
  unfold costOn
  rw [← Cuts.prices_add]
  apply Cuts.sum_le
  intro d m
  apply Cuts.sum_le
  intro z _
  have nn := (hist.snapshot m).delay
  by_cases live : d.before.active z
  · by_cases pos : 0 < d.move.1
    · rw [State.increase,if_pos live]
      exact Rat.mul_le_mul_of_nonneg_right (per_cell m z pos live K T Y) nn
    have eq : d.move.1 = 0 := by grind
    rw [State.increase,if_pos live,eq,Rat.mul_zero,Rat.mul_zero]
    exact Rat.le_refl
  rw [State.increase,if_neg live,Rat.mul_zero,Rat.mul_zero]
  exact Rat.le_refl

def localGain (J : Instance V) (gs : List (Frame V)) (K T Y : List V) :=
  value J Y - value J (restOf gs K T Y)

/-- Every set of right-hand visits may be priced against just the
right-hand survivors in the cells it reaches before hitting K. -/
theorem local_price (fixed : A x) (pair : Consecutive (rates J A x m) l r)
    (H G : Pairs V) (y : V) (cover : ∀ z, A z = true → z ∈ K)
    (sub : T ⊆ order J x y A H G r) :
    let fs := (Growth.run J A l).periods
    let gs := (Growth.run J A r).periods
    let Y := Growth.Completion.keep J G gs
    prices fs (only T K) ≤ l*localGain J gs K T Y + rounding J x m := by
  intro fs gs Y
  have hr := nonneg_rates J A x (ends pair).2
  have right := (record J A hr).1
  have step := (compare_only J fixed pair T (cover x fixed)).1
  have bill := subset_price right K T Y
  have pr := pruned right G
  have ok : costOn gs (T++Y) ≤ costOn gs Y :=
    covered_cost right (fun z i => right_covered J fixed hr y H G z (sub i))
  have take : ∀ z, A z = true → z ∈ restOf gs K T Y :=
    fun z a => protected_mem z (pr.fixed a) (cover z a) T gs
  have last := earlier_price right pr fixed (adjacent J A x m pair) take
  have join {a b t c d e q g : Rat} (dist : a ≤ b+2*t)
      (h : b+c ≤ d) (i : d ≤ e) (j : e-c ≤ q+g) : a ≤ q+(g+2*t) := by grind
  exact join step bill ok last

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
