import Orienteering.CutSeparation
import Orienteering.ParamPrices

namespace Orienteering.Growth.Cuts
open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A p : V → Bool}
  {fs gs : List (Frame V)} {s q b c : State V} {lam t d u : Rat} {x y z w : V}
  {m n : Nat} {S : V → Prop}

open Param Classical
variable {g : Region V → Rat} {η : Rat}

open Prune.Path
noncomputable section
variable {Q : Region V} {D : Region V} {μ : V → V → Rat} {o : Offer V}


variable {v : V} {ρ : Rat}

def early (Q : Region V) (x y v : V) (D : Region V) : Rat :=
  if meets Q D ∧ ¬ D x ∧ ¬ D y then atPoint v D else 0

def near (Q : Region V) (I : Instance V) (x y : V) (ρ : Rat) :=
  ∀ w, Q w → I.d x w ≤ ρ ∨ I.d y w ≤ ρ

theorem early_le (h : History I A lam fs s) (v : V) :
    prices fs (early Q x y v) ≤ time fs := by
  have k (D : Region V) : early Q x y v D ≤ atPoint v D := by
    unfold early atPoint; split <;> split <;> grind
  have le := prices_le h k
  rw [h.vertex_price] at le
  exact Rat.le_trans le (h.age_le v)

theorem touches (ne : period s t (early Q x y v) ≠ 0) :
    reaches s Q v ∧ s.rep x ≠ s.rep v ∧ s.rep y ≠ s.rep v := by
  apply Classical.byContradiction
  intro no
  apply ne
  refine Eq.trans (congr_total s.roots ?_) (sum_zero _)
  intro r _
  by_cases eq : s.rep r = s.rep v
  · have e : s.cell r = s.cell v := by unfold State.cell; rw [eq]
    have none : ¬(meets Q (s.cell v) ∧ ¬s.cell v x ∧ ¬s.cell v y) := no
    rw [e,early,if_neg none,Rat.zero_mul]
  simp [early,atPoint,State.cell,Ne.symm eq,Rat.zero_mul]

theorem reached_by (h : History I A lam fs s) (a : A x = true) (b : A y = true)
    (ok : next I s = some o) (close : near Q I x y ρ)
    (hit : reaches s Q v) (nx : s.rep x ≠ s.rep v) (ny : s.rep y ≠ s.rep v) :
    time (fs ++ [⟨s,o⟩]) ≤ ρ := by
  obtain ⟨w,eq,m⟩ := hit
  change s.rep w = s.rep v at eq
  rw [time_next]
  have age := h.sound.elapsed w
  have inc : 0 ≤ s.increase o.1 w := by
    have := delay h.sound ok
    unfold State.increase; split <;> grind
  have paid (u : V) (hu : A u = true) (diff : s.rep u ≠ s.rep v) :
      time fs + o.1 ≤ I.d u w := by
    have d := admissible h.sound ok (show s.rep u ≠ s.rep w by grind)
    have i : s.increase o.1 u = o.1 := if_pos (always_active h.sound hu)
    rw [i,State.gap,h.clock hu] at d
    grind
  rcases close _ m with l | r
  · exact Rat.le_trans (paid x a nx) l
  exact Rat.le_trans (paid y b ny) r

end

end Orienteering.Growth.Cuts
