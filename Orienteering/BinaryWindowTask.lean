import Orienteering.BinaryWindowDemand

namespace Orienteering.Binary

namespace Windows
open Bits Growth Geometry
open Discount
open Growth.Completion.Restricted.Series (Layout)
open Growth.Completion.Restricted.Series.Loops.Regions.Search
variable {k w n m b c i j t h l f s u M D H : Nat} {V : Type} [DecidableEq V]
    {I : Instance V} {T : Tables V} {β g B : Rat} {p q : Fraction}
    {A : V → V → Eval Fraction} {a : Eval Fraction}
    {xs ys vs zs : List V} {x y o : V} {par : Parameters}
    {guess : Guess V} {cs : List (List V)} {qs : List (V × V)}

def task (A : V → V → Eval Fraction) (w m : Nat) (a : Eval Fraction)
    (vs zs : List V) (qs : List (V × V)) (xs : List V) :=
  let keep := Geometry.choose (nearAny A w (Geometry.times w 4 a) xs) vs
  let vet := Geometry.choose (outsideSet (w+m) zs) vs
  let near := Geometry.choose (closePair A w a) (pairs vs)
  let need := demands (w+m) xs qs
  let overhead := 8*(vs.length+1)*(vs.length+1)
  (⟨⟨⟨keep.out,vet.out,near.out⟩,need.out⟩,
    keep.work+vet.work+near.work+need.work+overhead⟩ : Eval (Movement.Job V))

def taskCost (w k c j m : Nat) :=
  Geometry.chooseCost k (anyCost w c (timesCost w j) m)+
    Geometry.chooseCost k (findCost (w+m)+1)+Geometry.chooseCost (k*k) (pairCost w c j)+
    Geometry.chooseCost m (findCost (w+m))+8*(k+1)*(k+1)

theorem task_spec (d : Distances I k c A) (v : Value b j a g)
    (l : k ≤ w) (t : 4+b ≤ w) (s : vs.length ≤ k)
    (h : zs.length ≤ m) (e : qs.length ≤ m) (z : xs.length ≤ m) :
    (task A w m a vs zs qs xs).out = Queries.encodeJob vs (Carve.task I g zs qs xs) ∧
      (task A w m a vs zs qs xs).work ≤ taskCost w k c j m := by
  have b₀ : (pairs vs).length ≤ k*k := by
    rw [pairs,pair_count]
    exact Nat.mul_le_mul s s
  obtain ⟨a₁,u₁⟩ := Geometry.choose_spec
    (near_any d (v.times (Nat.le_refl 4) t) l t z) s
  obtain ⟨a₂,u₂⟩ := Geometry.choose_spec
    (outside_set (Nat.le_trans h (Nat.le_add_left m w))) s
  obtain ⟨a₃,u₃⟩ := Geometry.choose_spec (close_pair d v l (by omega)) b₀
  obtain ⟨a₄,u₄⟩ := demands_spec (Nat.le_trans z (Nat.le_add_left m w)) e
  constructor
  · simp only [task,a₁,a₂,a₃,a₄]
    rfl
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add u₁ u₂) u₃) u₄)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.succ_le_succ s)) (Nat.succ_le_succ s))

end Windows

end Orienteering.Binary
