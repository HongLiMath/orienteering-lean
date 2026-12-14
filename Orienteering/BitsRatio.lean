import Orienteering.BitsTotals

namespace Orienteering.Bits

open DP Discount

variable {D b c j k n m : Nat} {x y t : Rat}
  {V E : Type} {es : List E} {ends : E → V × V} {d f w : E → Rat}
  {bs : List (Block V)} {r : Limit} {rs : List Limit}

/-- All step lengths share the old denominator up to a single new
integer factor. Dividing by zero gives the same harmless bound. -/
def Ratio (D b c : Nat) (t : Rat) :=
  ∃ M : Nat, 0 < M ∧ M ≤ 2^c ∧ Scale (D*M) b t

theorem Ratio.zero (D b c : Nat) : Ratio D b c 0 :=
  ⟨1,by decide,one_le_pow _,Scale.zero ..⟩

theorem Scale.ratio (a : Scale D b x) (i : Scale 1 c y) :
    Ratio D b c (x/y) := by
  obtain ⟨m,ym,le⟩ := i
  rw [Rat.natCast_ofNat,Rat.mul_one] at ym
  by_cases zero : m = 0
  · rw [ym,zero,Rat.intCast_zero,Rat.div_def,Rat.inv_zero,Rat.mul_zero]
    exact Ratio.zero ..
  have ny : y ≠ 0 := by simpa [ym] using zero
  have eq : x / y * y = x := Rat.div_mul_cancel ny
  refine ⟨m.natAbs,Int.natAbs_pos.mpr zero,le,?_⟩
  rcases Int.natAbs_eq m with h | h
  · have k : y = (m.natAbs : Rat) := ym.trans (congrArg (fun z : Int => (z : Rat)) h)
    obtain ⟨u,ue,v⟩ := a
    refine ⟨u,?_,v⟩
    rw [Rat.natCast_mul,← k,← ue]
    rw [Rat.mul_comm (D : Rat),← Rat.mul_assoc,eq]
  · have k : y = -(m.natAbs : Rat) := ym.trans (congrArg (fun z : Int => (z : Rat)) h)
    obtain ⟨u,ue,v⟩ := a.neg
    refine ⟨u,?_,v⟩
    have z : (m.natAbs : Rat) = -y := by grind
    rw [Rat.natCast_mul,z,← ue]
    grind

theorem ratio_cap (h : ∀ r ∈ rs, Scale D b r.room ∧ Scale 1 c r.rate)
    (e : Limit.cap rs = some t) : Ratio D b c t := by
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    obtain ⟨⟨room,rate⟩,tail⟩ := List.forall_mem_cons.mp h
    rw [Limit.cap] at e
    cases g : Limit.cap rs with
    | none =>
      simp only [g] at e
      split at e
      · cases e
        exact room.ratio rate
      · contradiction
    | some v =>
      have p := ih tail
      simp only [g] at e
      split at e
      · cases e
        exact p g
      · cases e
        exact room.ratio rate

theorem ratio_step (h : ∀ r ∈ rs, Scale D b r.room ∧ Scale 1 c r.rate) :
    Ratio D b c (Limit.step rs) := by
  unfold Limit.step
  cases g : Limit.cap rs with
  | none => exact Ratio.zero ..
  | some v => exact ratio_cap h g

end Orienteering.Bits
