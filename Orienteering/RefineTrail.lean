import Orienteering.RefineStep

namespace Orienteering.Refine
open Growth Prune Prune.Trim Growth.Cuts
variable {V : Type} {I : Instance V} {x y z v w : V} {xs ys vs : List V}
  {n k m : Nat} {t r s : Rat}

open Growth.Completion.Restricted.Series.Loops

def trail (x y : V) (n k : Nat) :=
  (List.range k).map fun j => site x y n (j+1)

theorem trail_next (x y : V) (n k : Nat) :
    trail x y n (k+1) = trail x y n k ++ [site x y n (k+1)] := by
  simp [trail,List.range_succ]

theorem trail_end (x y : V) (n k : Nat) :
    Strip.ends (site x y n k) (.inl x :: trail x y n k) := by
  cases k with
  | zero => exact ⟨[],rfl⟩
  | succ k => exact ⟨.inl x :: trail x y n k,by rw [trail_next,List.cons_append]⟩

theorem trail_length (I : Instance V) (x y : V) (h : k ≤ n+1) :
    Strip.along (subdivide I n).d (.inl x :: trail x y n k) =
      (k:Rat) * (I.d x y / ((n+1:Nat):Rat)) := by
  induction k with
  | zero =>
    change (0:Rat) = 0 * _
    rw [Rat.zero_mul]
  | succ k ih =>
    rw [trail_next,← List.cons_append,along_last _ (trail_end ..),ih (by omega),
      small_step I x y (by omega),Rat.natCast_add]
    grind

theorem whole_edge (I : Instance V) (x y : V) (n : Nat) :
    Strip.along (subdivide I n).d (.inl x :: (trail x y n n ++ [.inl y])) = I.d x y := by
  have h := trail_length I x y (Nat.le_refl (n+1))
  rw [trail_next,site_end,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (divisor n))] at h
  exact h

theorem add_fine (step : I.d y z ≤ t) (last : Strip.ends y (x::xs))
    (small : Fine I t x xs) : Fine I t x (xs++[z]) := by
  induction xs generalizing x with
  | nil =>
    obtain rfl := Strip.end_single last
    exact ⟨step,trivial⟩
  | cons v vs ih =>
    obtain ⟨ys,e⟩ := Strip.end_cons last
    exact ⟨small.1,ih ⟨ys,e⟩ small.2⟩

theorem trail_fine (h : k ≤ n+1) (le : I.d x y ≤ ((n+1:Nat):Rat)*t) :
    Fine (subdivide I n) t (.inl x) (trail x y n k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [trail_next]
    apply add_fine _ (trail_end ..) (ih (by omega))
    rw [small_step I x y (by omega)]
    apply Rat.not_lt.mp
    intro bad
    have h := Rat.mul_lt_mul_of_pos_right bad (divisor n)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (divisor n)),Rat.mul_comm] at h
    exact Rat.not_lt.mpr le h

theorem trail_aux (x y : V) (n : Nat) (z : V) : Sum.inl z ∉ trail x y n n := by
  intro h
  obtain ⟨k,lt,e⟩ := List.mem_map.mp h
  rw [site,dif_pos (List.mem_range.mp lt)] at e
  contradiction

end Orienteering.Refine
