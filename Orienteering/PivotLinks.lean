import Orienteering.BandPivotTotal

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


/-- A component may attach at an interior vertex of another virtual
path. The point of attachment need not itself be a permanent vertex. -/
def link (A : V → Bool) (u : V) (t : Rat) := if A u then t else t+t

inductive Links (I : Instance V) (A : V → Bool) (H : Pairs V) :
    List V → (Region V → Rat) → Rat → Prop
  | start (v : V) (fixed : A v) : Links I A H [v] (fun _ => 0) 0
  | add {v u y : V} {vs : List V} {φ : Region V → Rat} {c : Rat}
      (tail : Links I A H vs φ c) (prev : y ∈ vs)
      (same : (seed I H).name u = (seed I H).name y) (fixed : A v) :
      Links I A H (v::vs) (fun D => φ D + link A u (across v u D))
        (c + link A u (I.d v u))

theorem period_link (s : State V) (t : Rat) (A : V → Bool) (u v : V) :
    period s t (fun D => link A u (across v u D)) = link A u (period s t (across v u)) := by
  by_cases p : A u = true <;> simp [link,p,period_add]

theorem Links.bound (hist : History I A lam fs s) (p : Links I A H vs φ c) :
    prices fs φ ≤ c := by
  induction p with
  | start =>
    unfold prices
    have z : ∀ q : State V, ∀ t, period q t (fun _ => 0) = 0 := by
      intro q t
      unfold period
      simp only [Rat.zero_mul,sum_zero]
    simp only [z,sum_zero,Rat.le_refl]
  | @add v u y vs φ c t mem same fix ih =>
    rw [prices_add]
    have b := hist.feasible v u
    by_cases p : A u = true <;> simp [link,p,prices_add] <;> grind

theorem Links.extend {G : Pairs V} (p : Links I A H vs φ c)
    (sub : ∀ i j, (seed I H).name i = (seed I H).name j →
      (seed I G).name i = (seed I G).name j) : Links I A G vs φ c := by
  induction p with
  | start v f => exact .start v f
  | add _ prev eq fixed ih => exact .add ih prev (sub _ _ eq) fixed

theorem link_active (a : Sound I A s) (fixed : A v) (pos : 0 ≤ t)
    (sep : s.rep v ≠ s.rep u) :
    2*t ≤ link A u (period s t (across v u)) := by
  rw [edge_period a,if_neg sep,State.increase,if_pos (always_active a fixed),link]
  split
  · next fu => rw [State.increase,if_pos (always_active a fu)]; grind
  rw [State.increase]
  split <;> grind


end Pivot
end
end Orienteering.Growth.Completion
