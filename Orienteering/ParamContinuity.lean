import Orienteering.ParamDrive

namespace Orienteering.Growth.Param

open DP Prune
variable {V : Type} [DecidableEq V] {I : Instance V} {A : V → Bool} {s q : State V}
  {x : V} {g : Region V → Rat} {t u z η lam : Rat} {m n : Nat}

variable {b c : State V} {e d : Rat}


/-- This number is used in the proof of continuity only. The program
never uses it to choose the spacing of multipliers. -/
def modulus (I : Instance V) : Nat → Rat
  | 0 => factor I
  | k+1 => factor I + modulus I k * (2 * factor I)

omit [DecidableEq V] in
theorem modulus_pos (I : Instance V) (k : Nat) : 0 ≤ modulus I k := by
  induction k with
  | zero => exact factor_pos I
  | succ k ih =>
    have a := factor_pos I
    have b := Rat.mul_nonneg ih (show 0 ≤ 2*factor I by grind)
    rw [modulus]
    grind

def Dist (a b e : Rat) : Prop := a ≤ b+e ∧ b ≤ a+e

variable {p r : Rat}

omit [DecidableEq V] in
theorem add_errors {k : Nat} {a b : Rat}
    (localBound : Dist a b (factor I*e))
    (later : Dist (p-a) (r-b) (modulus I k * (2*(factor I*e)))) :
    Dist p r (modulus I (k+1)*e) := by
  have eq : modulus I (k+1) * e = factor I*e + modulus I k*(2*(factor I*e)) := by
    rw [modulus,Rat.add_mul,Rat.mul_assoc,Rat.mul_assoc]
  rw [eq]
  unfold Dist at *
  grind

omit [DecidableEq V] in
theorem grow_bound {k : Nat} (pos : 0 ≤ e) (a : Dist p r (factor I*e)) :
    Dist p r (modulus I (k+1)*e) := by
  have b := Rat.mul_nonneg (modulus_pos I k)
    (show 0 ≤ 2*factor I by have := factor_pos I; grind)
  have := Rat.mul_nonneg b pos
  rw [modulus,Rat.add_mul]
  unfold Dist at *
  grind

/-- Split at the earliest pending event, charging the shorter joint
segment first. As in the monotonicity proof, ties go to the larger run. -/
theorem synchronized (w : Weights g) (k : Nat)
    (sm : Drive I A g n s t p) (lg : Drive I A g m q t r)
    (near : Close I s q e) (lock : Locked I q) (budget : n+m ≤ k) :
    Dist p r (modulus I k*e) := by
  induction k generalizing n m s q p r t e with
  | zero =>
    cases sm with
    | more => omega
    | finish a =>
      cases lg with
      | more => omega
      | finish b => exact (near.during lock w a b).2
  | succ k ih =>
    cases sm with
    | finish a ca =>
      cases lg with
      | finish b => exact grow_bound near.pos (near.during lock w a b).2
      | more b ble move tail =>
        obtain ⟨now,early⟩ := near.during lock w (a.front b.nonneg ble) b
        have after := now.large b.last move
        have later := ih (rest_finish a ca b.nonneg ble g) tail after
          ((lock.advance b.nonneg).action move) (by omega)
        apply add_errors early
        rw [show ∀ h j : Rat, h+j-h = j by intro h j; grind]
        exact later
    | more a ale smove stail =>
      cases lg with
      | finish b cb =>
        obtain ⟨now,early⟩ := near.during lock w a (b.front a.nonneg ale)
        have after := now.small a.last (b.ready cb a.nonneg ale) smove
        have later := ih stail (rest_finish b cb a.nonneg ale g) after
          (lock.advance a.nonneg) (by omega)
        apply add_errors early
        rw [show ∀ h j : Rat, h+j-h = j by intro h j; grind]
        exact later
      | more b ble lmove ltail =>
        rename_i i d first amount j d' second amount'
        by_cases earlier : d' ≤ d
        · obtain ⟨now,early⟩ := near.during lock w (a.front b.nonneg earlier) b
          have after := now.large b.last lmove
          have later := ih (rest_more a ale smove stail b.nonneg earlier) ltail after
            ((lock.advance b.nonneg).action lmove) (by omega)
          apply add_errors early
          rw [show period q d' g + amount' - period q d' g = amount' by grind]
          exact later
        · have le : d ≤ d' := by grind
          obtain ⟨now,early⟩ := near.during lock w a (b.front a.nonneg le)
          have after := now.small a.last (b.clear a.nonneg (by grind)) smove
          have later := ih stail (rest_more b ble lmove ltail a.nonneg le)
            after (lock.advance a.nonneg) (by omega)
          apply add_errors early
          rw [show period s d g + amount - period s d g = amount by grind]
          exact later

omit [DecidableEq V] in
theorem weight_pos (I : Instance V) : 0 ≤ peak I.w I.vertices := peak_nonneg _ _

theorem initial_close (I : Instance V) (A : V → Bool) (le : u ≤ z) :
    Close I (start I A u) (start I A z) ((z-u)*peak I.w I.vertices) := by
  have pos : 0 ≤ z-u := by grind
  have b := Rat.mul_nonneg pos (weight_pos I)
  refine ⟨b,start_order _ _ _ le,fun _ => by simp only [start]; grind,?_⟩
  intro r m _
  simp only [start,column_eq,groupSum,reserveAt,id_eq,if_true]
  rw [single_sum I.once,if_pos (I.complete r)]
  have := Rat.mul_le_mul_of_nonneg_left (peak_ge I.w (I.complete r)) pos
  have eq : (z-u)*I.w r = z*I.w r - u*I.w r := by grind
  rw [eq] at this
  grind

def scale (I : Instance V) := modulus I (6*I.vertices.length) * peak I.w I.vertices

omit [DecidableEq V] in
theorem scale_pos (I : Instance V) : 0 ≤ scale I := Rat.mul_nonneg (modulus_pos ..) (weight_pos _)

/-- The estimate also holds at a multiplier where inactive blocks remain
separate on one side. No genericity of penalties, lengths or ties is used. -/
theorem continuous_prices (I : Instance V) (fixed : A x = true) (w : Weights g)
    (pos : 0 ≤ u) (le : u ≤ z) :
    Dist (prices (run I A u).periods g) (prices (run I A z).periods g) ((z-u)*scale I) := by
  have bound : ∀ y, I.d x y ≤ radius I x := fun y => peak_ge _ (I.complete y)
  obtain ⟨n,small,sm⟩ := run_drive pos fixed w bound
  obtain ⟨m,big,lg⟩ := run_drive (Rat.le_trans pos le) fixed w bound
  have h := synchronized w (6*I.vertices.length) sm lg (initial_close I A le)
    (locked_start I A z) (by omega)
  rw [show (z-u)*scale I = modulus I (6*I.vertices.length) * ((z-u)*peak I.w I.vertices)
    by unfold scale; grind]
  exact h

end Orienteering.Growth.Param
