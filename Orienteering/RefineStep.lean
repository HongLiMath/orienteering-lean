import Orienteering.RefineMetric

namespace Orienteering.Refine
open Growth Prune Prune.Trim Growth.Cuts
variable {V : Type} {I : Instance V} {x y z v w : V} {xs ys vs : List V}
  {n k m : Nat} {t r s : Rat}

def site (x y : V) (n : Nat) : Nat → Node V n
  | 0 => .inl x
  | k+1 => if h : k < n then .inr (x,y,⟨k,h⟩) else .inl y

theorem site_end (x y : V) (n : Nat) : site x y n (n+1) = .inl y := by simp [site]

theorem divisor (n : Nat) : 0 < ((n+1:Nat):Rat) :=
  Rat.natCast_lt_natCast.mpr (Nat.succ_pos _)

theorem last_value (I : Instance V) (x y : V) (n : Nat) (v : V) :
    interpolant I x y n (n+1) v = I.d y v := by
  rw [interpolant,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (divisor n))]
  grind

theorem site_value (I : Instance V) (x y : V) (v : V) (le : k ≤ n+1) :
    coordOf I (site x y n k) v = interpolant I x y n k v := by
  cases k with
  | zero =>
    change I.d x v = _
    simp [interpolant,Rat.zero_mul,Rat.add_zero]
  | succ k =>
    rw [site]
    split
    · rfl
    have e : k = n := by omega
    rw [e,last_value]; rfl

theorem increment (I : Instance V) (x y : V) (v : V) (le : k ≤ n) :
    (coordOf I (site x y n (k+1)) v - coordOf I (site x y n k) v) * ((n+1:Nat):Rat) =
      I.d y v - I.d x v := by
  rw [site_value I x y v (by omega),site_value I x y v (by omega)]
  unfold interpolant
  rw [Rat.natCast_add]
  have h := Rat.div_mul_cancel (a := I.d y v - I.d x v) (Rat.ne_of_gt (divisor n))
  grind

theorem mul_gap {u v : Rat}
    (a : (u-v)*t ≤ r) (b : (v-u)*t ≤ r) : gap u v*t ≤ r := by
  unfold gap; split <;> assumption

theorem small_step (I : Instance V) (x y : V) (le : k ≤ n) :
    (subdivide I n).d (site x y n k) (site x y n (k+1)) = I.d x y / ((n+1:Nat):Rat) := by
  let r := I.d x y / ((n+1:Nat):Rat)
  have mult : r * ((n+1:Nat):Rat) = I.d x y := Rat.div_mul_cancel (Rat.ne_of_gt (divisor n))
  have nn := I.nonneg x y
  have pn := divisor n
  have nr : 0 ≤ r := by
    apply Rat.not_lt.mp
    intro lt
    have h := Rat.mul_lt_mul_of_pos_right lt pn
    grind
  apply Rat.le_antisymm
  · apply dist_le nr
    intro v
    have a := I.triangle x y v
    have b := I.triangle y x v
    rw [I.symm y x] at b
    have e := increment I x y v le
    apply Rat.not_lt.mp
    intro less
    have lt := Rat.mul_lt_mul_of_pos_right less pn
    apply Rat.not_le.mpr lt
    rw [mult]
    exact mul_gap (by grind) (by grind)
  apply Rat.not_lt.mp
  intro lt
  have h := coord_le I (site x y n k) (site x y n (k+1)) x
  have strict : gap (coordOf I (site x y n k) x) (coordOf I (site x y n (k+1)) x) < r :=
    Rat.not_le.mp (fun e => Rat.not_le.mpr lt (Rat.le_trans e h))
  have g := Rat.mul_lt_mul_of_pos_right strict pn
  have e := increment I x y x le
  rw [I.symm y x,I.diag] at e
  rw [mult] at g
  have hle (a b : Rat) : b-a ≤ gap a b := by unfold gap; split <;> grind
  have k := Rat.mul_le_mul_of_nonneg_right
    (hle (coordOf I (site x y n k) x) (coordOf I (site x y n (k+1)) x))
    (show 0 ≤ ((n+1:Nat):Rat) by grind)
  grind

end Orienteering.Refine
