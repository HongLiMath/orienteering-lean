import Orienteering.VirtualKeptCell

namespace Orienteering.Growth.Completion

open DP Prune Param
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool}
  {fs gs : List (Frame V)} {s q : State V} {lam t : Rat} {x y z i j : V}
  {H es : Pairs V} {f w : Wood V} {xs : List V} {F D : Region V}

open Classical
noncomputable section
variable {h : History I A lam fs s} {anchors : List V} {d : Frame V}

open Prune.Path
variable {S M : Region V} {v : V} {rows : V → List (Atom V)} {T : Hierarchy V}


namespace Pivot

open Cuts
variable {u : V} {vs ys : List V} {φ : Region V → Rat} {c : Rat}

namespace Contact

open Virtual
variable {G : Pairs V}

def waiting (K : List V) (z : V) (d : Frame V) : Rat :=
  if touches K d.before z then 0 else d.move.1

def delay (K : List V) (fs : List (Frame V)) (z : V) :=
  total (waiting K z) fs

theorem rate_le (snap : Sound I A d.before) (fixed : A z = true) (nn : 0 ≤ d.move.1)
    {K : List V} (mem : z ∈ K) (v : V) :
    rate K v d ≤ period d.before d.move.1 (across z v) := by
  rw [edge_units snap fixed,rate]
  apply Rat.mul_le_mul_of_nonneg_right _ nn
  apply Rat.natCast_le_natCast.mpr
  by_cases eq : d.before.rep z = d.before.rep v
  · rw [units,if_pos (show touches K d.before v from ⟨z,mem,eq⟩)]
    exact Nat.zero_le _
  rw [units,edgeUnits,if_neg eq]
  split <;> omega

theorem dominated (hist : History I A lam fs s) (fixed : A z) (H : Pairs V) (v : V) :
    loss (keep I H fs) fs v ≤ prices fs (across z v) := by
  apply sum_le
  intro d m
  exact rate_le (hist.snapshot m).sound fixed (hist.snapshot m).delay ((pruned hist H).fixed fixed) v

theorem stopped (move : Insert I A H G u y)
    (h : History I A lam fs s) (root : A x) (span : ∀ v, s.rep v = s.rep x)
    (m : d ∈ fs) (alive : v ∈ promoted I H G fs) (gone : v ∉ keep I H fs)
    (stop : touches (keep I H fs) d.before y) : rate (keep I H fs) v d = 0 := by
  obtain ⟨z,hz,eq⟩ := stop
  have eq' := move.retained_locality h root span m hz eq.symm v alive gone
  simp [rate,units,show touches (keep I H fs) d.before v from ⟨z,hz,eq'.symm⟩]

theorem delay_le (move : Insert I A H G u y)
    (h : History I A lam fs s) (root : A x) (span : ∀ v, s.rep v = s.rep x)
    (alive : v ∈ promoted I H G fs) (gone : v ∉ keep I H fs) :
    loss (keep I H fs) fs v ≤ 2*delay (keep I H fs) fs y := by
  have each (d : Frame V) (m : d ∈ fs) : rate (keep I H fs) v d ≤ 2 * waiting (keep I H fs) y d := by
    rw [waiting]
    split
    · next eq => rw [stopped move h root span m alive gone eq]; grind
    have le : units (keep I H fs) d.before v ≤ 2 := by unfold units; split <;> first | decide | (split <;> decide)
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) (h.snapshot m).delay
  unfold loss delay
  rw [← total_scale]
  exact sum_le fs each

end Contact
end Pivot
end
end Orienteering.Growth.Completion
