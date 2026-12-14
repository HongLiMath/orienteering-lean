import Orienteering.VirtualLocality

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Prune.Path
variable {S M Z U : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}
  {bs ps : List (V → Bool)} {p : V → Bool} {vs : List V} {E G : Prune.Graph V}

variable {b : Plan V} {W β : Rat} {L R : Discount.Gap.Slot V → Rat}
  {anchors ys zs : List V} {slot : DP.Slot V} {μ err : Rat}

namespace Virtual
variable {H' : Pairs V} {u : V} {X : Region V} {c δ δ' a d e : Rat}


variable {P B : Region V} {d₀ : Frame V}

private theorem frame (snap : Sound I A s) (fixed : A x = true) (nn : 0 ≤ t)
    (push : s.rep y = s.rep x → s.rep v = s.rep x) :
    period s t (across x v) ≤ 2*period s t (across x y) := by
  have bound : Pivot.edgeUnits s x v ≤ 2 * Pivot.edgeUnits s x y := by
    unfold Pivot.edgeUnits
    by_cases eq : s.rep x = s.rep y
    · rw [if_pos eq,if_pos (push eq.symm).symm]
      decide
    rw [if_neg eq]
    split <;> split <;> first | decide | (split <;> decide)
  rw [Pivot.edge_units snap fixed,Pivot.edge_units snap fixed]
  have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr bound) nn
  simpa only [Rat.natCast_mul,Rat.mul_assoc] using le

private theorem sum_frames (fs : List (Frame V)) (x v y : V)
    (each : ∀ d ∈ fs, period d.before d.move.1 (across x v) ≤
      2*period d.before d.move.1 (across x y)) :
    prices fs (across x v) ≤ 2*prices fs (across x y) := by
  induction fs with
  | nil => change (0:Rat) ≤ 2*0; grind
  | cons d ds ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp each
    specialize ih b
    change period d.before d.move.1 (across x v)+prices ds (across x v) ≤
      2*(period d.before d.move.1 (across x y)+prices ds (across x y))
    grind

/-- Charge a possibly different deleted vertex to the insertion.
No distance between those two vertices is assumed. -/
theorem Insert.leaf_price (move : Insert I A H H' u y)
    (h : History I A lam fs s) (fixed : A x) (span : ∀ v, s.rep v = s.rep x)
    (alive : v ∈ promoted I H H' fs) (deleted : v ∉ keep I H fs) :
    prices fs (across x v) ≤ 2*prices fs (across x y) := by
  apply sum_frames
  intro d mem
  exact frame (h.snapshot mem).sound fixed (h.snapshot mem).delay
    (fun eq => move.locality h fixed span mem (.inl fixed) eq v alive deleted)

end Virtual
end Orienteering.Growth.Completion
