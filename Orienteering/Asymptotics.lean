import Orienteering.TwoClusters

/-! Uniform polynomial bounds in the number of vertices. The lower
bound concerns actual row visits in the fallback even on instances
whose distances use just two nonzero integers. -/
namespace Orienteering

def Poly (f : Nat → Nat) := ∃ C d : Nat, ∀ n, f n ≤ C * (n+1)^d

namespace Poly
variable {f g : Nat → Nat}

theorem constant (c : Nat) : Poly (fun _ => c) :=
  ⟨c,0,fun n => by simp⟩

theorem input : Poly (fun n => n) :=
  ⟨1,1,fun n => by simp⟩

theorem plus (a : Poly f) (b : Poly g) : Poly (fun n => f n + g n) := by
  obtain ⟨C,d,F⟩ := a
  obtain ⟨D,e,G⟩ := b
  refine ⟨C+D,d+e,?_⟩
  intro n
  rw [Nat.add_mul]
  have h : 0 < n+1 := Nat.succ_pos _
  exact Nat.add_le_add
    (Nat.le_trans (F n) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (Nat.le_add_right _ _))))
    (Nat.le_trans (G n) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (Nat.le_add_left _ _))))

theorem times (a : Poly f) (b : Poly g) : Poly (fun n => f n * g n) := by
  obtain ⟨C,d,F⟩ := a
  obtain ⟨D,e,G⟩ := b
  refine ⟨C*D,d+e,?_⟩
  intro n
  rw [Nat.pow_add,Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul (F n) (G n)

theorem sq (t : Nat) (h : 4 ≤ t) : t*t ≤ 2^t := by
  induction t with
  | zero => omega
  | succ n ih =>
    by_cases hn : 4 ≤ n
    · specialize ih hn
      have b := Nat.mul_le_mul_right n hn
      rw [Nat.succ_mul,Nat.mul_succ,Nat.pow_succ]
      omega
    have eq : n = 3 := by omega
    subst n; decide

theorem exp (c : Nat) : c ≤ 2^c := by
  induction c with
  | zero => decide
  | succ c ih =>
    have : 0 < 2^c := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

theorem larger (C d : Nat) : ∃ n : Nat, C * (n+5+1)^d < 2^(n+4) := by
  let t := C+d+6
  let n := 2^t
  have h : 4 ≤ t := by unfold t; omega
  have small : 2^4 ≤ n := Nat.pow_le_pow_right (by decide) h
  have step : n + 5 + 1 ≤ 2^(t+1) := by
    rw [Nat.pow_succ]
    change n + 5 + 1 ≤ n*2
    omega
  have power : C+(t+1)*d ≤ n := by
    apply Nat.le_trans _ (sq t h)
    have next : d+2 ≤ t := by unfold t; omega
    have mul := Nat.mul_le_mul_left t next
    rw [Nat.mul_add] at mul
    rw [Nat.succ_mul]
    have : C+d+6 = t := rfl
    omega
  refine ⟨n, Nat.lt_of_le_of_lt (Nat.mul_le_mul (exp C) (Nat.pow_le_pow_left step d)) ?_⟩
  rw [← Nat.pow_mul,← Nat.pow_add]
  have m := Nat.pow_le_pow_right (show 0 < 2 by decide) power
  have p : 0 < 2^n := Nat.pow_pos (by decide)
  rw [Nat.pow_add _ n 4]
  omega

end Poly

/-- The quantifiers here range over actual runs of the screened
builder on a family with feasible budgets and distinct endpoints. -/
theorem TwoClusters.no_uniform_bound (C d : Nat) :
    ∃ n, C * ((TwoClusters.model n).vertices.length+1)^d <
      Adaptive.eachStrip (TwoClusters.model n) (TwoClusters.a n) (TwoClusters.z n)
        (Adaptive.fallback (TwoClusters.model n)) := by
  obtain ⟨n,large⟩ := Poly.larger C d
  refine ⟨n,?_⟩
  rw [TwoClusters.size]
  exact Nat.lt_of_lt_of_le large (TwoClusters.expensive n)

end Orienteering
