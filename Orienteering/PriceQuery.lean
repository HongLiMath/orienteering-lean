import Orienteering.PriceReplay

namespace Orienteering.Growth.Param.PriceGrid
open Meter Poly
variable {V : Type} [DecidableEq V] {I : Instance V} {b : Board V}
  {A : V → Bool} {t l h r : Rat} {e : Test V} {k m n j : Nat} {w : Range}

def runTo (I : Instance V) (A : V → Bool) (t : Rat) (k : Nat) (l : Rat) : Result (Cursor V) :=
  let p := firstBoard I A l
  let u := simulateTo I p.out t k
  ⟨u.out,p.work+u.work+I.vertices.length+3⟩

def runCost (n : Nat) := Meter.limit n + 4*(3*n)

theorem runTo_eq (I : Instance V) (A : V → Bool) (t : Rat) (k : Nat) (l : Rat) :
    (runTo I A t k l).out = execute I A t k l := by
  simp only [runTo,simulate_eq,initial_eq,execute]

theorem runTo_le (A : V → Bool) (t : Rat) (lp : 0 ≤ l) (cap : k ≤ 3*I.vertices.length) :
    (runTo I A t k l).work ≤ runCost I.vertices.length := by
  have first : History I A l [] (firstBoard I A l).out.state := by
    rw [initial_eq]
    exact .beginRun lp
  obtain ⟨init,size⟩ := initial_work I A l
  have budget := loop_bound first (Nat.le_of_eq size) k
  have bounded := Nat.le_trans (simulate_work I (firstBoard I A l).out t k)
    (Nat.add_le_add budget (Nat.mul_le_mul_left 4 cap))
  have ks := Nat.mul_le_mul_right (Meter.pass I.vertices.length) cap
  simp only [runTo,runCost,Meter.limit]
  omega

def query (I : Instance V) (A : V → Bool) (t : Rat) (e : Test V) (l : Rat) : Result Bool :=
  let u := runTo I A t (3*I.vertices.length) l
  ⟨read e u.out.state,u.work+12*I.vertices.length+18⟩

def queryCost (n : Nat) := runCost n+12*n+18

theorem query_eq (I : Instance V) (A : V → Bool) (t : Rat) (e : Test V) (l : Rat) :
    (query I A t e l).out = ask I A t e l := by
  simp only [query,runTo_eq,read_execute]

theorem query_le (I : Instance V) (A : V → Bool) (t : Rat) (e : Test V) (lp : 0 ≤ l) :
    (query I A t e l).work ≤ queryCost I.vertices.length := by
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (runTo_le A t lp (Nat.le_refl (3*I.vertices.length))) _) _

theorem runCost_poly : Poly runCost :=
  limit_poly.plus ((constant 4).times ((constant 3).times input))

theorem queryCost_poly : Poly queryCost :=
  (runCost_poly.plus ((constant 12).times input)).plus (constant 18)

end Orienteering.Growth.Param.PriceGrid
