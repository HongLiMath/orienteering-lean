import Orienteering.BandPayloadTotal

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

/-- The part of the wait during which the inserted vertex is inactive. -/
def asleep (K : List V) (v : V) (d : Frame V) : Rat :=
  if Pivot.Contact.touches K d.before v ∨ d.before.active v then 0 else d.move.1

def idleTime (K : List V) (fs : List (Frame V)) (v : V) :=
  total (asleep K v) fs

theorem first_period (snap : Sound J A s) (K : List V) (v : V) (t : Rat) :
    period s t (only [v] K) = if Pivot.Contact.touches K s v then 0 else s.increase t v := by
  have one (D : Prune.Region V) : hits (members [v]) D ↔ D v := by
    simp [hits,members]
  by_cases h : Pivot.Contact.touches K s v
  · rw [if_pos h]
    obtain ⟨z,mz,eq⟩ := h
    have zero : period s t (fun _ => 0) = 0 := by
      unfold period
      induction s.roots with
      | nil => rfl
      | cons a as ih => rw [total,ih,Rat.zero_mul,Rat.add_zero]
    refine Eq.trans (congr_total s.roots ?_) zero
    intro r _
    have no : ¬ (hits (members [v]) (s.cell r) ∧ ¬ hits (members K) (s.cell r)) :=
      fun p => p.2 ⟨z,mz,eq.trans ((one _).mp p.1)⟩
    rw [only,if_neg no]
  rw [if_neg h,← vertex_period snap t v]
  apply congr_total
  intro r _
  by_cases m : s.cell r v
  · have no : ¬ hits (members K) (s.cell r) :=
      fun ⟨z,i,j⟩ => h ⟨z,i,Eq.trans j (Eq.symm m)⟩
    rw [only,if_pos ⟨(one _).mpr m,no⟩,atPoint,if_pos m]
  rw [only,if_neg (fun p => m ((one _).mp p.1)),atPoint,if_neg m]

theorem delay_split (hist : History J A l fs s) (K : List V) (v : V) :
    delay K fs v = idleTime K fs v + prices fs (only [v] K) := by
  unfold Pivot.Contact.delay idleTime prices
  rw [← add_sum]
  apply congr_total
  intro d m
  rw [first_period (hist.snapshot m).sound]
  unfold waiting asleep State.increase
  grind

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
