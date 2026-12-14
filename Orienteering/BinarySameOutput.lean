import Orienteering.BinaryMixCost

namespace Orienteering.Binary

namespace Mixing
open Growth Growth.Meter
open Growth.Completion.Restricted.Series.Loops.Regions.Search.Evaluation
variable {X Y : Type} {k m n w i j h : Nat} {x y : Result X}
    {a b c d : Result (List X)} {xs : List X}

/-- Each invocation of the old procedure is allowed to spend at most
n steps. Its replacement has the same output and an overhead factor
of w+1. A bound for a parent also bounds every visited child. -/
def Sim {X : Type} (n w : Nat) (y x : Result X) :=
  x.work ≤ n → y.out = x.out ∧ y.work ≤ (w+1)*x.work

theorem unit_le (w i : Nat) : i ≤ (w+1)*i := by rw [Nat.succ_mul];omega

theorem Sim.same (n w : Nat) (x : Result X) : Sim n w x x :=
  fun _=>⟨rfl,unit_le w _⟩

theorem Sim.spend (p : Sim n w y x) (i j : Nat) :
    Sim n w (Result.mk y.out (i+y.work+j)) (Result.mk x.out (i+x.work+j)) := by
  intro le
  simp only at le
  obtain ⟨e,t⟩ := p (by omega)
  refine ⟨e,?_⟩
  simp only [Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (unit_le w i) t) (unit_le w j)

theorem Sim.charge (p : Sim n w a b) (i : Nat) :
    Sim n w (charged i a) (charged i b) := p.spend i 4

theorem Sim.first (p : Sim n w a b) (i : Nat) :
    Sim n w (firstRows i a) (firstRows i b) := by
  intro l
  simp only [firstRows] at l
  obtain ⟨e,t⟩ := p (by omega)
  refine ⟨congrArg (List.take i) e,?_⟩
  simp only [firstRows]
  rw [Nat.mul_add (w+1) b.work]
  exact Nat.add_le_add t (unit_le w (4*(i+1)))

theorem Sim.join (p : Sim n w a b) (q : Sim n w c d) :
    Sim n w (joinRows a c) (joinRows b d) := by
  intro l
  simp only [joinRows] at l
  obtain ⟨e,t⟩ := p (by omega)
  obtain ⟨f,u⟩ := q (by omega)
  simp only [joinRows,e,f,true_and]
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t u) (unit_le ..)) (unit_le ..)
end Mixing

end Orienteering.Binary
