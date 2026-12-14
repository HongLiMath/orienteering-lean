import Orienteering.BandArrivalChange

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

def factor {α : Type} (Q : α → Prop) (ps : List α) : Rat :=
  ((2^(ps.filter fun p => decide (Q p)).length : Nat) : Rat)

theorem factor_cons {α : Type} (Q : α → Prop) (p : α) (ps : List α) :
    factor Q (p::ps) = if Q p then factor Q ps * 2 else factor Q ps := by
  by_cases h : Q p
  · simp [factor,h,Nat.pow_succ,Rat.natCast_mul]
  simp [factor,h]

theorem factor_pos {α : Type} (Q : α → Prop) (ps : List α) :
    0 < factor Q ps := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))

theorem factor_large {α : Type} {Q : α → Prop} {ps : List α} (hit : ∃ p ∈ ps, Q p) :
    1 < factor Q ps := by
  have h : ∃ p, p ∈ ps.filter (fun p => decide (Q p)) := by
    obtain ⟨p,m,k⟩ := hit
    exact ⟨p,List.mem_filter.mpr ⟨m,decide_eq_true k⟩⟩
  obtain ⟨p,m⟩ := h
  have n := List.length_pos_of_mem m
  change ((1:Nat):Rat) < _
  apply Rat.natCast_lt_natCast.mpr
  generalize (ps.filter fun p => decide (Q p)).length = k at n ⊢
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ]
    have : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
    omega

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
