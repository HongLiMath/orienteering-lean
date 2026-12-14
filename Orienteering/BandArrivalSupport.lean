import Orienteering.BandArrivalPaid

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

/-- Only positive-price cells encountered before contact can contribute.
The reference set K is held fixed when changing the multiplier. -/
def affected (gs : List (Frame V)) (K T : List V) (w : V) : Prop :=
  ∃ d ∈ gs, 0 < d.move.1 ∧ ∃ r, d.before.active r ∧ d.before.cell r w ∧
    hits (members T) (d.before.cell r) ∧ ¬ hits (members K) (d.before.cell r)

def restOf (gs : List (Frame V)) (K T Y : List V) :=
  Y.filter fun w => decide (¬ affected gs K T w)

omit [DecidableEq V] in
theorem remaining (w : V) : w ∈ restOf gs K T Y ↔ w ∈ Y ∧ ¬ affected gs K T w := by
  simp [restOf]

omit [DecidableEq V] in
theorem protected_mem (w : V) (h : w ∈ Y) (mem : w ∈ K) (T : List V)
    (gs : List (Frame V)) : w ∈ restOf gs K T Y := by
  apply (remaining w).mpr
  refine ⟨h,?_⟩
  rintro ⟨d,_,_,r,_,hit,_,no⟩
  exact no ⟨w,mem,hit⟩

omit [DecidableEq V] in
theorem per_cell (m : d ∈ gs) (r : V) (pos : 0 < d.move.1) (active : d.before.active r)
    (K T Y : List V) :
    let D := d.before.cell r
    only T K D + met (members (restOf gs K T Y)) D ≤ met (members (T++Y)) D := by
  intro D
  have left : hits (members T) D → hits (members (T++Y)) D :=
    met_mono (fun {_} h => List.mem_append.mpr (.inl h)) D
  have right : hits (members (restOf gs K T Y)) D → hits (members (T++Y)) D :=
    met_mono (fun {z} h => List.mem_append.mpr (.inr ((remaining z).mp h).1)) D
  have no : hits (members T) D → ¬ hits (members K) D →
      ¬ hits (members (restOf gs K T Y)) D := by
    rintro meets miss ⟨z,mz,hit⟩
    exact ((remaining z).mp mz).2 ⟨d,m,pos,r,active,hit,meets,miss⟩
  unfold only met
  repeat' first | split | (solve | decide | grind)

end Arrival
end
end Common
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
