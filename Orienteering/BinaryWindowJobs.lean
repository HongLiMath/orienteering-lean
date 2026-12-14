import Orienteering.BinaryWindowTask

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

def jobs (A : V → V → Eval Fraction) (w m : Nat) (a : Eval Fraction)
    (vs zs : List V) (qs : List (V × V)) (cs : List (List V)) :=
  let z := visit (task A w m a vs zs qs) cs
  (⟨z.out.filter (fun t => !t.demands.isEmpty),z.work+8*(cs.length+1)⟩ : Eval _)

def jobsCost (w k c j m : Nat) := visitCost m (taskCost w k c j m)+8*(m+1)

theorem jobs_spec (d : Distances I k c A) (v : Value b j a g)
    (l : k ≤ w) (t : 4+b ≤ w) (s : vs.length ≤ k)
    (h : zs.length ≤ m) (e : qs.length ≤ m) (z : cs.length ≤ m)
    (r : ∀ xs ∈ cs, xs.length ≤ m) :
    (jobs A w m a vs zs qs cs).out = (Carve.jobs I g zs qs cs).map (Queries.encodeJob vs) ∧
      (jobs A w m a vs zs qs cs).work ≤ jobsCost w k c j m := by
  have p := fun xs hx => task_spec d v l t s h e (r xs hx)
  have eq : (visit (task A w m a vs zs qs) cs).out =
      (cs.map (Carve.task I g zs qs)).map (Queries.encodeJob vs) := by
    rw [visit_out,List.map_map]
    exact List.map_congr_left fun x hx => (p x hx).1
  constructor
  · simp only [jobs,eq,Carve.jobs,List.filter_map]
    rfl
  exact Nat.add_le_add (visit_work (fun x hx => (p x hx).2) z)
    (Nat.mul_le_mul_left 8 (Nat.succ_le_succ z))

end Windows

end Orienteering.Binary
