import Orienteering.BandArrivalSum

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

omit [DecidableEq V] in
theorem trail_bound (J : Instance V) (path : Trail x y es) :
    J.d x y ≤ total (metric J) es ∧
    ∀ e ∈ es, ∀ z, (z = e.1 ∨ z = e.2) →
      J.d x z + J.d z y ≤ total (metric J) es := by
  induction path with
  | nil =>
    simp only [total,J.diag]
    exact ⟨Rat.le_refl,fun e m => False.elim (List.not_mem_nil m)⟩
  | @cons v x y es trail ih =>
    rw [total]
    change J.d x y ≤ J.d x v + _ ∧ ∀ e ∈ _, ∀ z, _ → _ ≤ J.d x v + _
    have b := J.triangle x v y
    constructor
    · exact Rat.le_trans b (Rat.add_le_add_left.mpr ih.1)
    intro e m z h
    rcases List.mem_cons.mp m with rfl|later
    · dsimp only at h
      rcases h with rfl|rfl <;> grind [Instance.diag]
    have p := ih.2 e later z h
    have c := J.triangle x v z
    grind

theorem tight (hist : History J A l fs s) (edge : (graph fs).edge x y)
    (seg : J.d x z + J.d z y ≤ J.d x y) (a : x ∈ X) (b : y ∈ X) :
    costOn fs (z::X) ≤ costOn fs X := by
  have bound (D : Prune.Region V) :
      met (members (z::X)) D + across x y D ≤
        met (members X) D + (across x z D + across z y D) := by
    have one : hits (members (z::X)) D ↔ D z ∨ hits (members X) D := by
      simp [hits,members,or_and_right,exists_or]
    have l : D x → hits (members X) D := fun h => ⟨x,a,h⟩
    have r : D y → hits (members X) D := fun h => ⟨y,b,h⟩
    unfold met across Prune.Path.indicator
    rw [one]
    dsimp only
    repeat' first | split | (solve | decide | grind)
  have bill := Cuts.prices_le hist bound
  rw [Cuts.prices_add,Cuts.prices_add,Cuts.prices_add,hist.tight edge] at bill
  have h := hist.feasible x z
  have k := hist.feasible z y
  unfold costOn
  grind

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
