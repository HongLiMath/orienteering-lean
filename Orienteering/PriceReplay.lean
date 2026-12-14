import Orienteering.BandReturnFinish

namespace Orienteering.Growth.Param.PriceGrid
open Meter Poly
variable {V : Type} [DecidableEq V] {I : Instance V} {b : Board V}
  {A : V → Bool} {t l h r : Rat} {e : Test V} {k m n j : Nat} {w : Range}

/-- Stop as soon as the next event is after the requested time.
The cursor records the unspent time. -/
def simulateTo (I : Instance V) (b : Board V) (t : Rat) : Nat → Result (Cursor V)
  | 0 => ⟨⟨b.state,t⟩,4⟩
  | k+1 =>
    let p := choose I b
    match p.out with
    | none => ⟨⟨b.state,t⟩,p.work+6⟩
    | some o =>
      if o.1 ≤ t then
        let q := act I b o
        let u := simulateTo I q.out (t-o.1) k
        ⟨u.out,p.work+q.work+u.work+12⟩
      else ⟨⟨b.state,t⟩,p.work+8⟩

theorem simulate_eq (I : Instance V) (b : Board V) (t : Rat) (k : Nat) :
    (simulateTo I b t k).out = replay I ⟨b.state,t⟩ k := by
  induction k generalizing b t with
  | zero => rfl
  | succ k ih =>
    rw [simulateTo]
    simp only [choose_eq]
    cases eq : next I b.state with
    | none =>
      exact (frozen I ⟨b.state,t⟩ (by simp [tick,eq]) _).symm
    | some o =>
      by_cases yes : o.1 ≤ t
      · simp only [yes,if_true,ih,act_eq]
        rw [replay_succ]
        simp only [tick,eq,yes,if_true]
      simp only [yes,if_false]
      exact (frozen I ⟨b.state,t⟩ (by simp [tick,eq,yes]) _).symm

theorem simulate_work (I : Instance V) (b : Board V) (t : Rat) (k : Nat) :
    (simulateTo I b t k).work ≤ (Meter.loop I b k).work+4*k := by
  induction k generalizing b t with
  | zero => simp [simulateTo,Meter.loop]
  | succ k ih =>
    simp only [simulateTo,Meter.loop]
    cases (choose I b).out with
    | none => dsimp only; omega
    | some o =>
      dsimp only
      specialize ih (act I b o).out (t-o.1)
      split <;> dsimp only <;> omega

end Orienteering.Growth.Param.PriceGrid
