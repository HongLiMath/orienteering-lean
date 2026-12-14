import Orienteering.BandFieldTotal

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

def perGuess (c : Config) (I : Instance V) (a x y : V) (R : Rat) (g : Guess V) :
    Meter.Result (List (Loops.Port V)) :=
  let n := I.vertices.length
  let h := catalog (g.interior c I a x y R) (g.taskOf c x y).activeSet (g.coreJobs c I a x y R)
    (extent I c.width) (c.step n) (c.ticks n)
  let ps := expandRows (gridFronts I a R) h.out
  ⟨ps.out,h.work+ps.work+64*(n+1)*(n+1)⟩

theorem perGuess_eq (c : Config) (I : Instance V) (a x y : V) (R : Rat) (g : Guess V) :
    (perGuess c I a x y R g).out =
      (g.flags c I a x y R).flatMap fun f =>
        I.vertices.flatMap fun i => I.vertices.map fun j => Loops.Port.mk j (Cuts.front I a R f i j) := by
  simp only [perGuess,catalog_eq,expand_eq,gridFronts,Guess.flags]

theorem perGuess_le (c : Config) (I : Instance V) (a x y : V) (R : Rat) (g : Guess V) :
    (perGuess c I a x y R g).work ≤ pairCost I.vertices.length (c.ticks I.vertices.length) := by
  have sz := g.flag_count c I a x y R
  have cost := catalog_le (g.interior c I a x y R) (g.taskOf c x y).activeSet
    (g.job_count c I a x y R (c.ticks I.vertices.length)) (extent I c.width) (c.step I.vertices.length)
  simp only [perGuess,catalog_eq,pairCost]
  apply Nat.add_le_add_right
  apply Nat.add_le_add cost
  refine expand_le sz (fun _ _ => Nat.le_refl _) ?_
  rw [expand_eq]
  refine Nat.le_trans (flat_size ?_) (Nat.mul_le_mul_right _ sz)
  intro f _
  apply flat_size
  intro i _
  simp

theorem cost_poly (c : Config) : Poly fun n => pairCost n (c.ticks n) := by
  have t := (input.plus c.ticks_poly).plus (constant 2)
  have y := catalog_poly c.ticks_poly t
  have flags : Poly (fun n => flagBound n (c.ticks n)) :=
    ((constant 2).times (composed grid_poly t)).times ((c.ticks_poly.plus (constant 1)).times input)
  have f := expand_poly flags front_poly (flags.times Poly.square)
  exact (y.plus f).plus (((constant 64).times Poly.succ).times Poly.succ)

end Large
end Fields
end Metered
end Sweep

end Whole

end Orienteering.Discount.Carve.Band.Boundary
