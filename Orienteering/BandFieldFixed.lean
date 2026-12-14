import Orienteering.BandFieldCut

namespace Orienteering.Discount.Carve.Band.Boundary
open DP Growth Prune.Path Growth.Completion.Restricted.Series.Loops
variable {V : Type} {I : Instance V} {a z x y u v : V} {p : V → Rat} {t R c : Rat}
    {xs ys vs : List V} {e : V × V} {es : List (V × V)}

variable {Z : Zone V} {qs ds : List (V × V)} {n k h : Nat} {ts : List (Trip V)}
  {A : V → Bool} {lam D : Rat} {J : Instance V}
open Growth.Completion Prune Param
variable [DecidableEq V] {fs : List (Frame V)} {s : Growth.State V}
variable {l r η : Rat} {rows : V → List (Atom V)} {anchors : List V}
namespace Whole
variable {M : V → Bool} {m : Nat}

variable {b : Discount.Block V} {g : Rat}

open Growth.Completion.Virtual
variable {H H' : Pairs V} {ls zs : List V} {o : V}

namespace Sweep
namespace Metered
open Refine Poly
namespace Fields
open Growth.Completion.Restricted.Series Growth.Cuts Growth.Param.PriceGrid
variable {jobs : List Job} {d : Rat} {T : Nat → Nat}
namespace Large
open Growth.Completion.Restricted.Series.Landmarks
open Accuracy (extent stepSize times)

def fixed (c : Config) (I : Instance V) (a b : V) (R : Rat) :=
  let book := c.wholeBook I a b R
  let ids := List.range (book.ports.length+2)
  let B := book.states I a b
  Param.visits (fun i => Param.visits (fun j => Param.visits (fun y =>
    let J := localRewards I a (B.vertex i) y R (B.past i) (B.past j)
    let n := J.vertices.length
    everyJob (c.jobs J (B.vertex i) y) (extent J c.width) (c.step n) (c.ticks n))
      I.vertices) ids) ids

def fixedCost (c : Config) (n : Nat) := c.localCount n * (c.order n*jobCost (c.order n))

theorem fixed_poly (c : Config) : Poly (fixedCost c) :=
  c.local_poly.times (c.order_poly.times (composed jobCost_poly c.order_poly))

theorem fixed_le (c : Config) (I : Instance V) (a b : V) (R : Rat) :
    fixed c I a b R ≤ fixedCost c I.vertices.length := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (c.local_count I a b R))
  unfold fixed
  dsimp only
  rw [Nat.mul_assoc,Nat.mul_assoc]
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Nat.le_of_eq List.length_range))
  intro i _
  refine Nat.le_trans (Param.visits_bound ?_) (Nat.mul_le_mul_right _ (Nat.le_of_eq List.length_range))
  intro j _
  apply Param.visits_bound
  intro y _
  let B := (c.wholeBook I a b R).states I a b
  let J := localRewards I a (B.vertex i) y R (B.past i) (B.past j)
  exact everyJob_le (c.job_size J (B.vertex i) y) _ _

def work (c : Config) (I : Instance V) (a b : V) (R : Rat) :=
  let B := c.wholeBook I a b R
  fixed c I a b R + (cuts c I a R).work +
    (ports I a R (extent I R) (stepSize I R) (times I.vertices.length)).work +
    everyJob B.tasks B.limit B.mesh B.times

def cost (c : Config) (n : Nat) :=
  fixedCost c n + cutCost c n + portCost n + c.tableOrder n*jobCost (c.tableOrder n)

theorem work_poly (c : Config) : Poly (cost c) :=
  (((fixed_poly c).plus (cut_poly c)).plus portCost_poly).plus
    (c.table_poly.times (composed jobCost_poly c.table_poly))

theorem work_le (c : Config) (I : Instance V) (a b : V) (R : Rat) :
    work c I a b R ≤ cost c I.vertices.length :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (fixed_le c I a b R) (cuts_le c I a R))
    (ports_le I a R (extent I R) (stepSize I R))) (everyJob_le (c.book_size I a b R) _ _)

end Large
end Fields
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
