import Orienteering.TimedEndpoint

namespace Orienteering.Growth.Param.Timed

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x y : V} {g : Region V → Rat} {t u z η lam : Rat} {m n k : Nat}
  {fs gs : List (Frame V)} {i j : V} {l r limit : Rat} {js : List Job}

theorem sample_rate (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam) (clock : 0 ≤ t)
    (w : Weights g) : rate (sample I A lam t) g ≤ (I.vertices.length : Rat) := by
  obtain ⟨_,_,c⟩ := sample_course I fixed pos clock
  have init : History I A lam [] (start I A lam) := .beginRun pos
  obtain ⟨q,h,r,l⟩ := initial_history init t (3*I.vertices.length)
  have agree : Agrees q (sample I A lam t) := by
    unfold sample Agrees State.active
    rw [r,l]
    exact ⟨fun _ _ => Iff.rfl,fun _ => Iff.rfl⟩
  rw [← rate_equal h.sound c.sound agree]
  exact Rat.le_trans (rate_bounds q w).2 (Rat.natCast_le_natCast.mpr (roots_bound h))

theorem step_error (I : Instance V) (fixed : A x = true) (pos : 0 ≤ lam)
    (mesh : 0 ≤ η) (w : Weights g) (k : Nat) :
    Dist (amount I A lam ((k : Rat)*η) g) (amount I A lam (((k+1 : Nat) : Rat)*η) g)
      (2*error I.vertices.length η + η*I.vertices.length) := by
  have a := sampled (I := I) fixed w pos mesh k
  have b := sampled (I := I) fixed w pos mesh (k+1)
  have low := Rat.mul_nonneg (rate_bounds (sample I A lam ((k : Rat)*η)) w).1 mesh
  have high := Rat.mul_le_mul_of_nonneg_right
    (sample_rate I fixed pos (Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) mesh) w) mesh
  have eq : approximation I A lam η (k+1) g =
      approximation I A lam η k g + rate (sample I A lam ((k : Rat)*η)) g * η := by
    simp only [approximation,List.range_succ,total_append,total,Rat.add_zero]
  unfold Dist at *
  rw [eq] at b
  grind

def mixed (I : Instance V) (A : V → Bool) (l r η : Rat) (k : Nat) (g : Region V → Rat) :=
  amount I A l ((k : Rat)*η) g +
    (prices (run I A r).periods g - amount I A r (((k+1 : Nat) : Rat)*η) g)

def tolerance (n : Nat) (η : Rat) := 6 * error n η + η*n

theorem mixed_left (here : job I A ∈ js)
    (pair : Consecutive (grid js limit η m) l r)
    (fixed : A x = true) (mesh : 0 ≤ η) (cover : ∀ y, I.d x y ≤ (m : Rat)*η)
    (mk : k ≤ m) (w : Weights g) :
    Dist (prices (run I A l).periods g) (mixed I A l r η k g)
      (tolerance I.vertices.length η) := by
  have gap := local_gap here pair
  have a := endpoint here pair fixed mesh mk w
  have c := step_error I fixed (Rat.le_trans gap.low gap.order) mesh w k
  have b := endpoint_prices here pair fixed mesh cover w
  unfold mixed tolerance
  unfold Dist at *
  grind

end Orienteering.Growth.Param.Timed
